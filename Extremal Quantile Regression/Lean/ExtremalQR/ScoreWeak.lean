import ExtremalQR.ScoreLaw
import ExtremalQR.Intermediate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic.Linarith

/-!
The approximation argument is adapted from FiniteLevy.lean in the DR-with-Selection certification.
A tight sequence of laws on a finite coordinate grid converges weakly if the
characteristic functions of all scalar projections converge to those of the
target law. The compact approximation below keeps the approximating polynomial
bounded on the entire state space, so its tail integral is controlled by
the same tightness bound used to choose the compact set.
-/

open MeasureTheory Filter Set BoundedContinuousFunction Complex
open scoped Topology BoundedContinuousFunction ENNReal

noncomputable section

namespace ExtremalQR.ScoreWeak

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


open Real RCLike RealInnerProductSpace in
/-- For tight real laws, the pointwise characteristic-function limit gives genuine weak
convergence. The limit on the right is in mathlib's topology of probability measures. -/
theorem weak_of_tight_characters {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (tight : IsTightMeasureSet (Set.range fun n => (μ n : Measure ℝ)))
    (cf : ∀ t, Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (charFun ν t))) :
    Tendsto μ atTop (𝓝 ν) := by
  let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := bilinFormOfRealInner
  have hL : Continuous fun p : ℝ × ℝ => L p.1 p.2 := continuous_inner
  let A := charPoly continuous_probChar hL
  have hs := separatesPoints_charPoly continuous_probChar probChar_ne_one hL
    (fun v hv => DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩)
  let c : (ℝ →ᵇ ℝ) →ₐ[ℝ] (ℝ →ᵇ ℂ) :=
    RCLike.ofRealAm.compLeftContinuousBounded ℝ RCLike.lipschitzWith_ofReal
  let AR := (A.restrictScalars ℝ).comap c
  apply weak_of_tight_real_algebra tight AR
  · dsimp only [AR,c]
    rw [RCLike.restrict_toContinuousMap_eq_toContinuousMapStar_restrict]
    exact Subalgebra.SeparatesPoints.rclike_to_real hs
  · have hc (g : ℝ →ᵇ ℂ) (hg : g ∈ A) :
        Tendsto (fun n => ∫ x, g x ∂(μ n)) atTop (𝓝 (∫ x, g x ∂ν)) := by
      obtain ⟨w,hw⟩ := (mem_charPoly g).mp hg
      have rep (law : ProbabilityMeasure ℝ) :
          ∫ x, g x ∂law = ∑ t ∈ w.support, w t * charFun law t := by
        rw [hw,integral_finset_sum]
        · apply Finset.sum_congr rfl
          intro t _
          rw [integral_const_mul]
          rfl
        · intro t _
          exact (BoundedContinuousFunction.integrable (law : Measure _) (char continuous_probChar hL t)).const_mul _
      simp_rw [rep]
      exact tendsto_finset_sum _ (fun t _ => (cf t).const_mul _)
    intro g hg
    have hlim := hc (c g) hg
    change Tendsto (fun n => ∫ x, (↑(g x) : ℂ) ∂(μ n)) atTop (𝓝 (∫ x, (↑(g x) : ℂ) ∂ν)) at hlim
    have eqint (law : ProbabilityMeasure ℝ) :
        (∫ x, (↑(g x) : ℂ) ∂law) = ↑(∫ x, g x ∂law) :=
      integral_ofReal (𝕜 := ℂ) (μ := (law : Measure _)) (f := g)
    simp_rw [eqint] at hlim
    simpa only [Function.comp_def, Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hlim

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

open ProbabilityTheory ExtremalQR.Intermediate

/-- The common sample-row denominator is √(Tp), where p is the event probability. -/
def score {Ω S : Type*} {N : ℕ} (X : Fin N → Ω → S) (A : Set S) (p : ℝ) (ω : Ω) : ℝ :=
  (∑ i, (eventHit A (X i ω)-p))/Real.sqrt (p*(N:ℝ))

theorem measurable_score {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {N : ℕ} (X : Fin N → Ω → S) (hm : ∀ i, Measurable (X i))
    (A : Set S) (hA : MeasurableSet A) (p : ℝ) : Measurable (score X A p) := by
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_const.indicator hA).comp (hm i)).sub measurable_const)

/-- The second moment of the normalized score equals `1-p`. Chebyshev's bound therefore
holds uniformly over all rows, including the increasingly rare tail levels. -/
theorem score_tail_bound {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    {N : ℕ} (X : Fin N → Ω → S) (hm : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = ν) (A : Set S) (hA : MeasurableSet A) (p : ℝ) (hp : 0 < p)
    (hprob : ν.real A = p) (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    P {w | r ≤ |score X A p w|} ≤ ENNReal.ofReal (1/r^2) := by
  let v := fun x => eventHit A x-p
  let Y := fun i w => v (X i w)
  let R : Ω → ℝ := ∑ i : Fin N, Y i
  let c := (Real.sqrt (p*(N:ℝ)))⁻¹
  have mv : Measurable v := (measurable_const.indicator hA).sub measurable_const
  have hv : MemLp v 2 ν :=
    ((memLp_const (1:ℝ)).indicator hA).sub (memLp_const p)
  have hy (i : Fin N) : MemLp (Y i) 2 P := by
    rw [← hlaw i] at hv
    exact hv.comp_of_map (hm i).aemeasurable
  have mn : ∫ x, v x ∂ν = 0 := by
    dsimp only [v, eventHit]
    rw [integral_sub ((integrable_const (1:ℝ)).indicator hA) (integrable_const p)]
    rw [integral_indicator_const _ hA, integral_const]
    simp [hprob]
  have ymean (i : Fin N) : ∫ w, Y i w ∂P = 0 := by
    rw [← mn, ← hlaw i, integral_map (hm i).aemeasurable mv.aestronglyMeasurable]
  have varY (i : Fin N) : variance (Y i) P = p-p*p := by
    rw [variance_of_integral_eq_zero (X := Y i) (mv.comp (hm i)).aemeasurable (ymean i)]
    have h := nested_score_covariance ν hA hA Subset.rfl
    rw [hprob] at h
    change (∫ w, v (X i w)^2 ∂P) = _
    rw [← integral_map (hm i).aemeasurable ((mv.pow_const 2).aestronglyMeasurable), hlaw i]
    simpa [v, sq] using h
  have hR : MemLp R 2 P := memLp_finset_sum' _ fun i _ => hy i
  have mR : ∫ w, R w ∂P = 0 := by
    simp only [R, Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hy i).integrable one_le_two)]
    simp [ymean]
  have vR : variance R P = N*(p-p*p) := by
    rw [IndepFun.variance_sum (X := Y) (s := Finset.univ) (fun i _ => hy i)
      (fun i _ j _ hij => (ind.comp (fun _ => v) (fun _ => mv)).indepFun hij)]
    simp [varY]
    ring
  have hnorm : c^2*(N*(p-p*p)) = 1-p := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [hp.ne', hN']
    ring
  have h := meas_ge_le_variance_div_sq (hR.const_mul c) hr
  rw [integral_const_mul, mR, mul_zero, variance_mul, vR, hnorm] at h
  have h' : P {w | r ≤ |score X A p w|} ≤ ENNReal.ofReal ((1-p)/r^2) := by
    simpa [score, c, R, Y, v, Finset.sum_apply, div_eq_inv_mul] using h
  exact h'.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))

/-- The intercept-only intermediate score in Lemma 9.6(i) converges in distribution to
the standard normal law under the paper's i.i.d. rare-event assumptions. -/
theorem iid_score_weak {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p : ℕ → ℝ) (X : ∀ n, Fin (T n) → Ω → S)
    (hm : ∀ n i, Measurable (X n i)) (ind : ∀ n, iIndepFun (X n) P)
    (hlaw : ∀ n i, P.map (X n i) = ν) (A : ℕ → Set S) (hA : ∀ n, MeasurableSet (A n))
    (prob : ∀ n, ν.real (A n) = p n) (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hp' : ∀ n, p n ≤ 1) (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n*(T n:ℝ)) atTop atTop) :
    Tendsto (fun n => (⟨P.map (score (X n) (A n) (p n)),
      isProbabilityMeasure_map ((measurable_score _ (hm n) _ (hA n) _).aemeasurable)⟩ : ProbabilityMeasure ℝ))
      atTop (@nhds (ProbabilityMeasure ℝ) _ ⟨gaussianReal 0 1,inferInstance⟩) := by
  apply weak_of_tight_characters
  · rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (1/r^2)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop (0:ℝ)).and (hlim.eventually_le_const hε)).exists
    refine ⟨Icc (-r) r,isCompact_Icc,?_⟩
    rintro _ ⟨n,rfl⟩
    change P.map (score (X n) (A n) (p n)) (Icc (-r) r)ᶜ ≤ ε
    rw [Measure.map_apply (measurable_score _ (hm n) _ (hA n) _) measurableSet_Icc.compl]
    apply le_trans (measure_mono _) ((score_tail_bound P ν _ (hm n) (ind n) (hlaw n) _ (hA n)
      (p n) (hp n) (prob n) (hT n) hr).trans he)
    intro w hw
    exact le_of_not_gt (fun h => hw (abs_le.mp h.le))
  · exact ScoreLaw.iid_score_charFun P ν T p X hm ind hlaw A hA prob hT hp hp' hsmall hcount

end ExtremalQR.ScoreWeak
