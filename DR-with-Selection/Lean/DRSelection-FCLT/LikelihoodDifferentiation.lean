import LikelihoodEntries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The cell labels depend only on the observation and the wage threshold.
At a fixed threshold these labels are constant as the coefficients vary, so
the observed, sample and population derivatives retain the same three cells. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
open DRSelection.ScoreIncrements DRSelection.FCLT.BracketULLN
noncomputable section
namespace DRSelection.Model
variable {d k : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Both denominators in the paper's score formulas have uniform positive
lower bounds, including the product of the two selected cell masses. -/
theorem compact_score_denominators (A : Fin 3 → Fin k → Fin d → ℝ)
    (a : Fin 3 → Fin k → ℝ) (K : Set (Vec d)) (S : Set (Vec k))
    (hK : IsCompact K) (hS : IsCompact S) :
    ∃ c > 0, ∀ θ ∈ K, ∀ z ∈ S, let p := indices A a (θ,z)
      c ≤ probability .selected p * probability .unselected p ∧
      c ≤ probability .below p * probability .above p := by
  obtain ⟨c,hc,h⟩ := compact_probability_floor A a K S hK hS
  refine ⟨c*c,mul_pos hc hc,?_⟩
  intro θ hθ z hz
  exact ⟨mul_le_mul (h _ _ _ hθ hz) (h _ _ _ hθ hz) hc.le (probability_pos _ _).le,
    mul_le_mul (h _ _ _ hθ hz) (h _ _ _ hθ hz) hc.le (probability_pos _ _).le⟩

noncomputable def observedEntry (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (y : ℝ) (θ : Vec d) : Z × W → ℝ :=
  score D Y (fun i t z => likelihoodEntry A a s dirs i (t,reg z)) y θ

omit [MeasurableSpace Z] [MeasurableSpace W] in
theorem observation_entry_derivative (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (y : ℝ) (θ v : Vec d) (w : Z × W) (t : ℝ) :
    HasDerivAt (fun u : ℝ => observedEntry A a s dirs reg D Y y (θ+u • v) w)
      (observedEntry A a s (v::dirs) reg D Y y (θ+t • v) w) t := by
  classical
  have path : HasDerivAt (fun u : ℝ => θ+u • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add θ)
  have branch (i : Fin 3) : HasDerivAt
      (fun u : ℝ => likelihoodEntry A a s dirs i (θ+u • v,reg w.1))
      (likelihoodEntry A a s (v::dirs) i (θ+t • v,reg w.1)) t := by
    have sm : ContDiff ℝ ∞ (fun l => likelihoodEntry A a s dirs i (l,reg w.1)) :=
      (smooth_likelihoodEntry A a s dirs i).comp (contDiff_id.prodMk contDiff_const)
    exact ((sm.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t path
  by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
    simp only [observedEntry,score,hd,hy,if_true,if_false] <;> apply branch

omit [MeasurableSpace Z] [MeasurableSpace W] in
theorem sample_entry_derivative {Ω : Type*}
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (y : ℝ) (θ v : Vec d) (X : ℕ → Ω → Z × W) (n : ℕ) (o : Ω) (t : ℝ) :
    HasDerivAt (fun u : ℝ => DRSelection.FCLT.BracketULLN.average X (observedEntry A a s dirs reg D Y y (θ+u • v)) n o)
      (DRSelection.FCLT.BracketULLN.average X (observedEntry A a s (v::dirs) reg D Y y (θ+t • v)) n o) t := by
  unfold DRSelection.FCLT.BracketULLN.average
  exact (HasDerivAt.sum fun i _ => observation_entry_derivative A a s dirs reg D Y y θ v (X i o) t).div_const _

theorem measurable_observedEntry (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (hm : Measurable reg)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (y : ℝ) (θ : Vec d) : Measurable (observedEntry A a s dirs reg D Y y θ) := by
  apply measurable_score hD hY
  intro i _
  exact ((smooth_likelihoodEntry A a s dirs i).continuous.comp
    (continuous_const.prodMk continuous_id)).measurable.comp hm

omit [MeasurableSpace Z] [MeasurableSpace W] in
/-- The observed branch admits one uniform bound on the compact product of
a parameter line segment and the regressor support. -/
theorem line_bound (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (S : Set (Vec k)) (hS : IsCompact S)
    (support : ∀ z, reg z ∈ S) (D : Set W) (Y : W → ℝ) (y : ℝ) (θ v : Vec d) :
    ∃ B : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ w, |observedEntry A a s dirs reg D Y y (θ+t • v) w| ≤ B := by
  classical
  let f := fun p : Fin 3 × ℝ × Vec k => |likelihoodEntry A a s dirs p.1 (θ+p.2.1 • v,p.2.2)|
  have hf : Continuous f := by
    apply continuous_prod_of_discrete_left.2
    intro i
    exact ((smooth_likelihoodEntry A a s dirs i).continuous.comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd)).abs
  have compact : IsCompact ((univ : Set (Fin 3)) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ S)) :=
    isCompact_univ.prod (isCompact_Icc.prod hS)
  obtain ⟨B,hb⟩ := compact.bddAbove_image hf.continuousOn
  refine ⟨B,?_⟩
  intro t ht w
  have bound (i : Fin 3) : |likelihoodEntry A a s dirs i (θ+t • v,reg w.1)| ≤ B :=
    hb ⟨(i,t,reg w.1),⟨mem_univ _,ht,support _⟩,rfl⟩
  unfold observedEntry score
  split_ifs <;> apply bound

theorem integrable_observedEntry (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (hm : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (support : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (y : ℝ) (θ : Vec d) : Integrable (observedEntry A a s dirs reg D Y y θ) P := by
  obtain ⟨B,hB⟩ := line_bound A a s dirs reg S hS support D Y y θ 0
  apply (integrable_const B).mono' (measurable_observedEntry A a s dirs reg hm D hD Y hY y θ).aestronglyMeasurable
  exact .of_forall fun w => by simpa using hB 0 (by constructor <;> norm_num) w

/-- Differentiation of each population likelihood or score coordinate passes
under the expectation at every coefficient value. A uniform bound on a
compact directional segment supplies domination of the derivatives. -/
theorem population_entry_derivative (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (hm : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (support : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (y : ℝ) (θ v : Vec d) :
    HasDerivAt (fun u : ℝ => ∫ w, observedEntry A a s dirs reg D Y y (θ+u • v) w ∂P)
      (∫ w, observedEntry A a s (v::dirs) reg D Y y θ w ∂P) 0 := by
  let F := fun (l : List (Vec d)) (t : ℝ) => observedEntry A a s l reg D Y y (θ+t • v)
  have meas l t : AEStronglyMeasurable (F l t) P :=
    (measurable_observedEntry A a s l reg hm D hD Y hY y _).aestronglyMeasurable
  obtain ⟨B,hB⟩ := line_bound A a s dirs reg S hS support D Y y θ v
  obtain ⟨L,hL⟩ := line_bound A a s (v::dirs) reg S hS support D Y y θ v
  have int : Integrable (F dirs 0) P := by
    apply (integrable_const B).mono' (meas _ _)
    exact .of_forall fun w => hB 0 (by constructor <;> norm_num) w
  have bd : ∀ᵐ w ∂P, ∀ x ∈ Metric.ball (0 : ℝ) 1, ‖F (v::dirs) x w‖ ≤ L := by
    apply ae_of_all
    intro w x hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hx
    exact hL _ ⟨hx.1.le,hx.2.le⟩ _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F dirs) (F' := F (v::dirs)) (μ := P) zero_lt_one (.of_forall (meas dirs)) int
    (meas _ 0) bd (integrable_const L)
    (.of_forall fun w t _ => observation_entry_derivative A a s dirs reg D Y y θ v w t)
  simpa only [F,zero_smul,add_zero] using h.2

end DRSelection.Model
