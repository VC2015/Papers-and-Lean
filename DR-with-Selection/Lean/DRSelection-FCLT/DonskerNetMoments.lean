import IidSymmetrization
import MarginalClassCLT

/-! For two covariate indices the ordinary empirical increment is a
normalized iid sum. Its second moment is bounded by the squared L² distance.
Bounded continuous truncations carry the same bound to the path limit. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Empirical
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace DRSelection.TwoClass

private theorem canonical_increment_bound {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] (f : S → ℝ) (mf : Measurable f) (lp : MemLp f 2 P)
    (n : ℕ) (hn : 0 < n) :
    let Q := Measure.pi (fun _ : Fin n => P)
    let Y := fun x : Fin n → S => (Real.sqrt n)⁻¹ * ∑ i : Fin n, (f (x i) - ∫ z, f z ∂P)
    Measurable Y ∧ MemLp Y 2 Q ∧ (∫ x, (Y x)^2 ∂Q) ≤ ∫ z, (f z)^2 ∂P := by
  intro Q Y
  let g (z:S) := f z - ∫ u, f u ∂P
  have mg : Measurable g := mf.sub_const _
  have lg : MemLp g 2 P := lp.sub (memLp_const _)
  have zero : (∫ z, g z ∂P) = 0 := by simp [g,integral_sub (lp.integrable one_le_two) (integrable_const _)]
  let H (i : Fin n) (x : Fin n → S) := g (x i)
  have law (i : Fin n) : IdentDistrib (H i) g Q P := by
    refine ⟨(mg.comp (measurable_pi_apply i)).aemeasurable,mg.aemeasurable,?_⟩
    change Q.map (g ∘ Function.eval i) = P.map g
    rw [← Measure.map_map mg (measurable_pi_apply i),iid_coordinate_law]
  have lh i : MemLp (H i) 2 Q := (law i).memLp_iff.mpr lg
  have mh i : Measurable (H i) := mg.comp (measurable_pi_apply i)
  have varg : variance g P = variance f P := by
    rw [variance_of_integral_eq_zero mg.aemeasurable zero,variance_eq_integral mf.aemeasurable]
  let hsum := ∑ i : Fin n, H i
  have ls : MemLp hsum 2 Q := memLp_finset_sum' _ (fun i _ => lh i)
  have ms : Measurable hsum := by
    have eval : hsum = (fun x => ∑ i : Fin n, H i x) := funext fun x => Finset.sum_apply _ _ _
    rw [eval]
    exact Finset.measurable_sum _ (fun i _ => mh i)
  have sumZero : (∫ x, hsum x ∂Q) = 0 := by
    simp only [hsum,Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (lh i).integrable one_le_two)]
    simp [fun i => (law i).integral_eq,zero]
  have ind := (iid_coordinate_independent P n).comp (fun _ => g) (fun _ => mg)
  have hs : variance hsum Q = n * variance f P := by
    rw [show variance hsum Q = _ from IndepFun.variance_sum (X:=H) (s:=Finset.univ)
      (fun i _ => lh i) (fun i _ j _ hij => ind.indepFun hij)]
    simp [fun i => (law i).variance_eq,varg]
  let a := (Real.sqrt n)⁻¹
  have same : Y = fun x => a * hsum x := by
    funext x
    simp [Y,a,hsum,H,g,Finset.sum_apply]
  rw [same]
  refine ⟨ms.const_mul _,ls.const_mul _,?_⟩
  have zm : (∫ x, a * hsum x ∂Q) = 0 := by rw [integral_const_mul,sumZero,mul_zero]
  rw [← variance_of_integral_eq_zero (ms.const_mul a).aemeasurable zm,variance_mul,hs]
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [a,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n),← mul_assoc,inv_mul_cancel₀ nn,one_mul]
  exact variance_le_expectation_sq lp.aestronglyMeasurable

/-- Uniform upper bounds for expectations of nonnegative, bounded
truncations imply the same upper bound for the full first moment. -/
private theorem moment_from_truncations {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (Z : E → ℝ) (mz : Measurable Z) (pos : ∀ z, 0 ≤ Z z) (b : ℝ) (bb : 0 ≤ b)
    (bounds : ∀ k : ℕ, (∫ z, min (k:ℝ) (Z z) ∂ν) ≤ b) : Integrable Z ν ∧ (∫ z, Z z ∂ν) ≤ b := by
  let tr (k : ℕ) z := min (k:ℝ) (Z z)
  let L (k : ℕ) z := ENNReal.ofReal (tr k z)
  have mt k : Measurable (tr k) := measurable_const.min mz
  have nt k z : 0 ≤ tr k z := le_min (Nat.cast_nonneg _) (pos z)
  have it k : Integrable (tr k) ν := (integrable_const (k:ℝ)).mono' (mt k).aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (nt k z)]; exact min_le_left _ _))
  have mono : Monotone L := fun i j hij z => ENNReal.ofReal_le_ofReal (min_le_min_right _ (by exact_mod_cast hij))
  have rep (z : E) : (⨆ k, L k z) = ENNReal.ofReal (Z z) := by
    apply le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_right _ _))
    obtain ⟨k,hk⟩ := exists_nat_ge (Z z)
    exact (show ENNReal.ofReal (Z z) = L k z by simp [L,tr,min_eq_right hk]) ▸ le_iSup (fun t => L t z) k
  have bd : (∫⁻ z, ENNReal.ofReal (Z z) ∂ν) ≤ ENNReal.ofReal b := by
    simp_rw [← rep]
    rw [lintegral_iSup (fun k => (mt k).ennreal_ofReal) mono]
    apply iSup_le
    intro k
    change (∫⁻ z, ENNReal.ofReal (tr k z) ∂ν) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (it k) (ae_of_all _ (nt k))]
    exact ENNReal.ofReal_le_ofReal (bounds k)
  have iz : Integrable Z ν := ⟨mz.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ pos)).mpr (bd.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨iz,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal iz (ae_of_all _ pos)] at bd
  exact (ENNReal.ofReal_le_ofReal_iff bb).mp bd

/-- The canonical ordinary Donsker limit has increment second moments
bounded by the squared L²(P) distances of the indexing functions. -/
theorem canonical_hj_increment_moments {S I : Type*} [MeasurableSpace S] [TopologicalSpace I]
    [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    (P : Measure S) [IsProbabilityMeasure P] (m : S → I →ᵇ ℝ)
    (meas : ∀ i, Measurable (fun z => m z i)) (lp : ∀ i, MemLp (fun z => m z i) 2 P)
    (X : (n : ℕ) → (Fin n → S) → I →ᵇ ℝ)
    (row : ∀ n x i, X n x i = (Real.sqrt n)⁻¹ * ∑ j : Fin n, (m (x j) i - ∫ z, m z i ∂P))
    (ν : ProbabilityMeasure (I →ᵇ ℝ))
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (X n x))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _))))
    (i j : I) : Integrable (fun z : I →ᵇ ℝ => (z i-z j)^2) (ν : Measure _) ∧
      (∫ z : I →ᵇ ℝ, (z i-z j)^2 ∂(ν : Measure _)) ≤ ∫ s, (m s i-m s j)^2 ∂P := by
  let f s := m s i - m s j
  let Z (z : I →ᵇ ℝ) := (z i - z j)^2
  have mf : Measurable f := (meas i).sub (meas j)
  have lf : MemLp f 2 P := (lp i).sub (lp j)
  have cz : Continuous Z := ((BoundedContinuousFunction.continuous_eval_const (x:=i)).sub
    (BoundedContinuousFunction.continuous_eval_const (x:=j))).pow 2
  apply moment_from_truncations (ν : Measure _) Z cz.measurable (fun z => sq_nonneg _)
    (∫ s, (f s)^2 ∂P) (integral_nonneg (fun _ => sq_nonneg _))
  intro k
  let φ : (I →ᵇ ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min (k:ℝ) (Z z))
    (continuous_const.min cz) k (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Nat.cast_nonneg k) (sq_nonneg _))]
      exact min_le_left _ _)
  apply le_of_tendsto (hj φ)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let Q := Measure.pi (fun _ : Fin n => P)
  let Y := fun x : Fin n → S => (Real.sqrt n)⁻¹ * ∑ h : Fin n, (f (x h) - ∫ s, f s ∂P)
  obtain ⟨mY,lY,bY⟩ := canonical_increment_bound P f mf lf n hn
  have same (x : Fin n → S) : X n x i - X n x j = Y x := by
    rw [row,row]
    dsimp [Y,f]
    rw [integral_sub ((lp i).integrable one_le_two) ((lp j).integrable one_le_two),← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  let val x := min (k:ℝ) ((Y x)^2)
  have eq : (fun x => φ (X n x)) = val := by funext x; change min _ ((X n x i - X n x j)^2) = _; rw [same]
  have mv : Measurable val := measurable_const.min (mY.pow_const 2)
  have iv : Integrable val Q := (integrable_const (k:ℝ)).mono' mv.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (Nat.cast_nonneg k) (sq_nonneg _))]; exact min_le_left _ _))
  rw [eq,(OuterWeak.expectations_of_measurable Q val mv iv).1]
  exact (integral_mono iv lY.integrable_sq (fun x => min_le_right _ _)).trans bY

end DRSelection.TwoClass
