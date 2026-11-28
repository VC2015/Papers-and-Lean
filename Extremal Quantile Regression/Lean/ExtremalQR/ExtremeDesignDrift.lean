import ExtremalQR.Extreme

/-! At an extreme rank below one, the quantile regression line is a supporting
line of the sample. Its point of support depends on the empirical design mean.
These lemmas isolate that dependence in the stationary case of Theorem 4.1. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace ExtremalQR.Extreme

abbrev Line := ℝ × ℝ

/-- Height of an affine line with intercept and slope given by the two coordinates. -/
def Line.height (z : Line) (x : ℝ) := z.1 + z.2 * x

private theorem continuous_height : Continuous (fun t : Line × ℝ => t.1.height t.2) := by
  unfold Line.height
  fun_prop

/-- For a fitted line, the sum of its positive violations bounds each violation.
Lowering its intercept by that sum removes the whole penalty at a cost of only
the rank times the sum. At a rank below one, every minimizer is therefore feasible. -/
theorem low_rank_support {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (m k : ℝ)
    (hk : 0 < k) (hk' : k < 1) (z : Line) :
    let Q := fun w : Line => -k * w.height m + ∑ i ∈ s, hinge (y i) (w.height (x i))
    (∀ w, Q z ≤ Q w) ↔
      (∀ i ∈ s, z.height (x i) ≤ y i) ∧
      ∀ w : Line, (∀ i ∈ s, w.height (x i) ≤ y i) → w.height m ≤ z.height m := by
  classical
  intro Q
  let H (w : Line) := ∑ i ∈ s, hinge (y i) (w.height (x i))
  let lower (w : Line) : Line := (w.1 - H w, w.2)
  have one_le (w : Line) {i} (hi : i ∈ s) : w.height (x i) - y i ≤ H w :=
    (le_max_left _ 0).trans (Finset.single_le_sum
      (f := fun j => hinge (y j) (w.height (x j))) (fun _ _ => le_max_right _ _) hi)
  have feasible (w : Line) (i) (hi : i ∈ s) : (lower w).height (x i) ≤ y i := by
    have h := one_le w hi
    change w.1 - H w + w.2 * x i ≤ y i
    dsimp only [Line.height] at h
    linarith
  have zero_of_feasible (w : Line) (h : ∀ i ∈ s, w.height (x i) ≤ y i) : H w = 0 :=
    Finset.sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr (h i hi))
  have shifted (w : Line) : (lower w).height m = w.height m - H w := by
    simp only [lower, Line.height]
    ring
  have nonneg (w : Line) : 0 ≤ H w := Finset.sum_nonneg fun _ _ => le_max_right _ _
  constructor
  · intro opt
    have bound := opt (lower z)
    change -k * z.height m + H z ≤ -k * (lower z).height m + H (lower z) at bound
    rw [shifted, zero_of_feasible _ (feasible z)] at bound
    have hz : H z = 0 := by
      by_contra ne
      have pos := lt_of_le_of_ne (nonneg z) (Ne.symm ne)
      nlinarith [mul_pos (sub_pos.mpr hk') pos]
    refine ⟨fun i hi => sub_nonpos.mp ((one_le z hi).trans hz.le), ?_⟩
    intro w hw
    have h := opt w
    change -k * z.height m + H z ≤ -k * w.height m + H w at h
    rw [hz, zero_of_feasible _ hw] at h
    by_contra! lt
    nlinarith only [h, mul_pos hk (sub_pos.mpr lt)]
  · rintro ⟨hz, opt⟩ w
    have h := opt (lower w) (feasible w)
    rw [shifted] at h
    change -k * z.height m + H z ≤ -k * w.height m + H w
    rw [zero_of_feasible _ hz]
    nlinarith [mul_le_mul_of_nonneg_left h hk.le,
      mul_nonneg (sub_nonneg.mpr hk'.le) (nonneg w)]

/-- If each limiting point constraint is eventually present and the target
design point converges, any bounded sequence of supporting lines converges to
the unique maximizing feasible line at that target. -/
theorem support_limit {ι : Type*} (x y : ι → ℝ) (m : ℕ → ℝ) {v : ℝ}
    (hm : Tendsto m atTop (𝓝 v)) (z : ℕ → Line) (limit : Line)
    {K : Set Line} (compact : IsCompact K) (bounded : ∀ᶠ n in atTop, z n ∈ K)
    (constraints : ∀ i, ∀ᶠ n in atTop, (z n).height (x i) ≤ y i)
    (optimal : ∀ᶠ n in atTop, limit.height (m n) ≤ (z n).height (m n))
    (unique : ∀ w : Line, (∀ i, w.height (x i) ≤ y i) →
      limit.height v ≤ w.height v → w = limit) :
    Tendsto z atTop (𝓝 limit) := by
  apply compact.tendsto_nhds_of_unique_mapClusterPt bounded
  intro w _ cluster
  obtain ⟨φ, hφ, hw⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq cluster
  have hm' := hm.comp hφ.tendsto_atTop
  apply unique
  · intro i
    exact le_of_tendsto (continuous_height.continuousAt.tendsto.comp
      (hw.prodMk_nhds (tendsto_const_nhds (x := x i)))) (hφ.tendsto_atTop.eventually (constraints i))
  · exact le_of_tendsto_of_tendsto
      (continuous_height.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hm'))
      (continuous_height.continuousAt.tendsto.comp (hw.prodMk_nhds hm'))
      (hφ.tendsto_atTop.eventually optimal)

/-- Negative-response hit indicators can be independent even when the positive
responses share a design shock. A hit on the negative half-space is a measurable
function of the current independent innovation alone. -/
theorem rare_hits_independent {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ι → Ω → ℝ × ℝ) (ind : iIndepFun Z P) (shock : Ω → ℝ)
    (scale : ℝ) (hs : 0 < scale) (F : Set (ℝ × ℝ)) (hF : MeasurableSet F)
    (negative : ∀ t ∈ F, t.1 < 0) :
    let obs := fun i w => if (Z i w).1 ≤ 1/2 then
      (-(Z i w).1⁻¹ / scale, (Z i w).2) else (1/scale, shock w * |(Z i w).2|)
    iIndepFun (fun i w => F.indicator (fun _ => (1:ℝ)) (obs i w)) P := by
  classical
  intro obs
  let f := fun t : ℝ × ℝ => if t.1 ≤ 1/2 then
    F.indicator (fun _ => (1:ℝ)) (-t.1⁻¹ / scale, t.2) else 0
  have mf : Measurable f := by
    apply Measurable.ite (measurableSet_le measurable_fst measurable_const)
    · apply (measurable_const.indicator hF).comp
      fun_prop
    · exact measurable_const
  apply (ind.comp (fun _ => f) (fun _ => mf)).congr
  intro i
  exact ae_of_all _ fun w => by
    by_cases h : (Z i w).1 ≤ 1/2
    · simp only [Function.comp_apply, f, obs, if_pos h]
    · have hn : (1/scale, shock w * |(Z i w).2|) ∉ F := fun hit =>
        (not_lt_of_ge (le_of_lt (one_div_pos.mpr hs))) (negative _ hit)
      simp only [Function.comp_apply, f, obs, if_neg h, Set.indicator_of_not_mem hn]

/-- The sample mean splits into the average of the negative-response marks
and a common shock times the average of the positive-response magnitudes. -/
theorem design_mean_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℕ → Ω → ℝ) (shock : Ω → ℝ)
    (ia : Integrable (A 0) P) (ib : Integrable (B 0) P)
    (pa : Pairwise fun i j => IndepFun (A i) (A j) P)
    (pb : Pairwise fun i j => IndepFun (B i) (B j) P)
    (da : ∀ i, IdentDistrib (A i) (A 0) P P) (db : ∀ i, IdentDistrib (B i) (B 0) P P)
    (ea : ∫ w, A 0 w ∂P = 0) (eb : ∫ w, B 0 w ∂P = 1/4) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, (A i w + shock w * B i w)) / n) atTop (𝓝 (shock w / 4)) := by
  filter_upwards [strong_law_ae_real A ia pa da, strong_law_ae_real B ib pb db] with w ha hb
  rw [ea] at ha
  rw [eb] at hb
  have h := ha.add (hb.const_mul (shock w))
  convert h using 1
  · ext n
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · ring

/-- The three constraints distinguish the intercept at design targets zero
and one quarter. Each bound is sharp, achieved by the indicated supporting line. -/
theorem distinct_supporting_lines :
    let left : Line := (-3, -1)
    let right : Line := (-13/4, 1)
    let feasible := fun w : Line => w.height (-3/4) ≤ -9/4 ∧
      w.height (1/8) ≤ -25/8 ∧ w.height (3/4) ≤ -5/2
    feasible left ∧ feasible right ∧
    (∀ w : Line, feasible w → w.height 0 ≤ left.height 0 ∧
      w.height (1/4) ≤ right.height (1/4)) ∧ right.height 0 < left.height 0 := by
  dsimp only [Line.height]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  rintro w ⟨hl, hm, hr⟩
  constructor <;> linarith

end ExtremalQR.Extreme
