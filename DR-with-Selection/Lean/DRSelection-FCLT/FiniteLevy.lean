import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic.Linarith

/-!
A tight sequence of laws on a finite coordinate grid converges weakly if the
characteristic functions of all scalar projections converge to those of the
target law. The compact approximation below keeps the approximating polynomial
bounded on the entire state space, so its tail integral is controlled by
the same tightness bound used to choose the compact set.
-/

open MeasureTheory Filter Set BoundedContinuousFunction Complex
open scoped Topology BoundedContinuousFunction ENNReal

noncomputable section

namespace DRSelection.FiniteLevy

private theorem bounded_approximation {X : Type*} [TopologicalSpace X]
    (A : Subalgebra ℝ (X →ᵇ ℝ)) (separates : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (f : X →ᵇ ℝ) {K : Set X} (compact : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ A, (∀ x, ‖g x‖ ≤ ‖f‖ + 2*η) ∧ (∀ x ∈ K, ‖g x - f x‖ ≤ 2*η) := by
  obtain ⟨g,⟨u,hu,rfl⟩,hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates f compact hη
  let B := ‖f‖+η
  let clip := fun t : ℝ => max (-B) (min B t)
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) hη.le
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-‖u‖) ‖u‖ clip
    ((continuous_const.max (continuous_const.min continuous_id)).continuousOn) η hη
  let g : X →ᵇ ℝ := Polynomial.aeval u p
  have hg : g ∈ A := by
    rw [show g = (Polynomial.aeval (⟨u,hu⟩ : A) p : X →ᵇ ℝ) by
      simp [g]]
    exact Subtype.property _
  have heval (x : X) : g x = p.eval (u x) := by
    have heq := Polynomial.aeval_algHom_apply (toContinuousMapₐ ℝ) u p
    exact (congrArg (fun h : C(X,ℝ) => h x) heq.symm).trans (Polynomial.aeval_continuousMap_apply _ _ _)
  have happ (x : X) : |g x - clip (u x)| < η := by
    rw [heval]
    exact hp _ (abs_le.mp (u.norm_coe_le_norm x))
  refine ⟨g,hg,fun x => ?_,fun x hx => ?_⟩
  · have hh : |clip (u x)| ≤ B := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    have he := abs_sub_abs_le_abs_sub (g x) (clip (u x))
    change |g x| ≤ ‖f‖+2*η
    dsimp [B] at hh
    linarith [happ x]
  · have huclose : |u x-f x| < η := hnear x hx
    have hfbound := abs_le.mp (f.norm_coe_le_norm x)
    have hud := abs_lt.mp huclose
    have huB : -B ≤ u x ∧ u x ≤ B := by dsimp [B]; constructor <;> linarith [hfbound.1,hfbound.2,hud.1,hud.2]
    have hclip : clip (u x) = u x := by simp [clip,min_eq_right huB.2,max_eq_right huB.1]
    have h₁ := happ x
    rw [hclip] at h₁
    exact (abs_sub_le (g x) (u x) (f x)).trans (by linarith)

/-- Tightness extends convergence of expectations on a separating real
algebra to all bounded continuous tests. -/
theorem weak_of_tight_real_algebra {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (tight : IsTightMeasureSet (Set.range (fun n => (μ n : Measure X))))
    (A : Subalgebra ℝ (X →ᵇ ℝ)) (sep : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (conv : ∀ g ∈ A, Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := min (ε/8) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ 1/2 := min_le_right _ _
  have hηε : η ≤ ε/8 := min_le_left _ _
  let C := 2*‖f‖+2
  have hC : 0 < C := by dsimp [C]; positivity
  have hcompact := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (tight.union (isTightMeasureSet_singleton (μ := (ν : Measure X))))
  obtain ⟨K,hK,hmK⟩ := hcompact (ENNReal.ofReal (η/C)) (ENNReal.ofReal_pos.mpr (div_pos hη hC))
  obtain ⟨g,hg,hgB,hgK⟩ := bounded_approximation A sep f hK hη
  have hi (π : ProbabilityMeasure X) (hπ : (π : Measure X) Kᶜ ≤ ENNReal.ofReal (η/C)) :
      |(∫ x, g x ∂π) - ∫ x, f x ∂π| ≤ 3*η := by
    have htail : (π : Measure X).real Kᶜ ≤ η/C := ENNReal.toReal_le_of_le_ofReal (div_nonneg hη.le hC.le) hπ
    have hnorm (x : X) : ‖g x-f x‖ ≤ C :=
      (norm_sub_le _ _).trans ((add_le_add (hgB x) (f.norm_coe_le_norm x)).trans (by dsimp [C]; linarith))
    have hsub := norm_integral_sub_setIntegral_le (μ := (π : Measure X)) (ae_of_all _ hnorm)
      hK.isClosed.measurableSet ((g.integrable _).sub (f.integrable _))
    have htail' : (π : Measure X).real Kᶜ * C ≤ η :=
      (mul_le_mul_of_nonneg_right htail hC.le).trans_eq (div_mul_cancel₀ _ hC.ne')
    have hs := norm_setIntegral_le_of_norm_le_const (μ := (π : Measure X))
      (f := fun x => g x-f x) (measure_lt_top _ K) hgK
    have hπK : (π : Measure X).real K ≤ 1 := (measureReal_mono (μ := (π : Measure X)) (subset_univ K)).trans_eq (by simp)
    have hs' : ‖∫ x in K, g x - f x ∂π‖ ≤ 2*η :=
      hs.trans (by simpa using mul_le_mul_of_nonneg_left hπK (show 0 ≤ 2*η by positivity))
    have hsplit := norm_sub_norm_le (∫ x, g x - f x ∂π) (∫ x in K, g x - f x ∂π)
    rw [← integral_sub (g.integrable _) (f.integrable _), ← Real.norm_eq_abs]
    linarith
  have hgconv := Metric.tendsto_nhds.mp (conv g hg) η hη
  filter_upwards [hgconv] with n hn
  have h₁ := hi (μ n) (hmK _ (Or.inl ⟨n,rfl⟩))
  have h₂ := hi ν (hmK _ (Or.inr rfl))
  rw [Real.dist_eq] at hn ⊢
  have h₃ := abs_sub_le (∫ x, f x ∂(μ n)) (∫ x, g x ∂(μ n)) (∫ x, f x ∂ν)
  have h₄ := abs_sub_le (∫ x, g x ∂(μ n)) (∫ x, g x ∂ν) (∫ x, f x ∂ν)
  rw [abs_sub_comm] at h₁
  linarith


private noncomputable def gridPair (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x t => ∑ i, x i * t i)
    (fun _ _ _ => by simp [add_mul,Finset.sum_add_distrib])
    (fun _ _ _ => by simp [mul_assoc,Finset.mul_sum])
    (fun _ _ _ => by simp [mul_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp [mul_left_comm,Finset.mul_sum])

private theorem gridPair_cont (k : ℕ) :
    Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => gridPair k p.1 p.2 := by
  change Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => ∑ i, p.1 i * p.2 i
  fun_prop

private theorem gridPair_nondegenerate (k : ℕ) (v : Fin k → ℝ) (hv : v ≠ 0) : gridPair k v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  intro h
  have hh := congrArg (fun m : (Fin k → ℝ) →ₗ[ℝ] ℝ => m (Pi.single i 1)) h
  change ∑ j, v j * (Pi.single i (1:ℝ) : Fin k → ℝ) j = 0 at hh
  simp [Pi.single_apply, mul_ite] at hh
  exact hi hh

open Real RCLike in
/-- Characteristic-function convergence for every linear projection of a
tight grid law implies weak convergence of the joint law. The target can
be any probability law on the grid, including a singular Gaussian. -/
theorem weak_of_projected_characters {k : ℕ}
    {μ : ℕ → ProbabilityMeasure (Fin k → ℝ)} {ν : ProbabilityMeasure (Fin k → ℝ)}
    (tight : IsTightMeasureSet (Set.range (fun n => (μ n : Measure (Fin k → ℝ)))))
    (projections : ∀ t : Fin k → ℝ,
      Tendsto (fun n => ∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i*t i) : ℂ)*Complex.I) ∂(μ n))
        atTop (𝓝 (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i*t i) : ℂ)*Complex.I) ∂ν))) :
    Tendsto μ atTop (𝓝 ν) := by
  let A := charPoly continuous_probChar (gridPair_cont k)
  have hs := separatesPoints_charPoly continuous_probChar probChar_ne_one (gridPair_cont k) (gridPair_nondegenerate k)
  let c : ((Fin k → ℝ) →ᵇ ℝ) →ₐ[ℝ] ((Fin k → ℝ) →ᵇ ℂ) :=
    RCLike.ofRealAm.compLeftContinuousBounded ℝ RCLike.lipschitzWith_ofReal
  let AR := (A.restrictScalars ℝ).comap c
  apply weak_of_tight_real_algebra tight AR
  · dsimp only [AR,c]
    rw [RCLike.restrict_toContinuousMap_eq_toContinuousMapStar_restrict]
    exact Subalgebra.SeparatesPoints.rclike_to_real hs
  · have hc (g : (Fin k → ℝ) →ᵇ ℂ) (hg : g ∈ A) :
        Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)) := by
      obtain ⟨w,hw⟩ := (mem_charPoly g).mp hg
      have rep (law : ProbabilityMeasure (Fin k → ℝ)) :
          ∫ x, g x ∂law = ∑ t ∈ w.support, w t *
            (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i * t i) : ℂ)*Complex.I) ∂law) := by
        rw [hw,integral_finset_sum]
        · apply Finset.sum_congr rfl
          intro t ht
          rw [integral_const_mul]
          rfl
        · intro t _
          exact (BoundedContinuousFunction.integrable (law : Measure _) (char continuous_probChar (gridPair_cont k) t)).const_mul _
      simp_rw [rep]
      exact tendsto_finset_sum _ (fun t _ => (projections t).const_mul _)
    intro g hg
    have hlim := hc (c g) hg
    change Tendsto (fun n => ∫ x, (↑(g x) : ℂ) ∂(μ n)) atTop (𝓝 (∫ x, (↑(g x) : ℂ) ∂ν)) at hlim
    have eqint (law : ProbabilityMeasure (Fin k → ℝ)) :
        (∫ x, (↑(g x) : ℂ) ∂law) = ↑(∫ x, g x ∂law) :=
      integral_ofReal (𝕜 := ℂ) (μ := (law : Measure _)) (f := g)
    simp_rw [eqint] at hlim
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hlim

end DRSelection.FiniteLevy
