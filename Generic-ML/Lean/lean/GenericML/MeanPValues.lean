import GenericML.MedianSplitPrediction
import GenericML.MeanPValueStability
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Twice the arithmetic mean is a valid merged p-value under the marginal
law of a uniformly sampled split. The collection may be arbitrarily dependent. -/
open MeasureTheory ProbabilityTheory Set Finset
open GenericML.FiniteSplits
namespace GenericML.MeanPValues
noncomputable section

def merged {k : ℕ} (x : Fin k → ℝ) := min 1 (2*FiniteSplits.average x)
def lowerPartial (a x : ℝ) := max (a-x) 0

private theorem integrablePartial {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : Ω → ℝ} (meas : Measurable P) (nn : ∀ w, 0≤P w)
    {a : ℝ} (ha : 0≤a) : Integrable (fun w => lowerPartial a (P w)) μ := by
  apply (integrable_const (μ := μ) a).mono' ((measurable_const.sub meas).max measurable_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [nn w]) ha)

/-- Integrating the one-split CDF gives the lower partial expectation. Only
the marginal probabilities at thresholds from zero through a enter the bound. -/
theorem lowerPartialExpectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {P : Ω → ℝ} (meas : Measurable P) (nn : ∀ w, 0≤P w)
    {a γ : ℝ} (ha : 0≤a)
    (margin : ∀ u, 0≤u → u≤a → μ.real {w | P w≤u} ≤ u+γ) :
    (∫ w, lowerPartial a (P w) ∂μ) ≤ a^2/2+a*γ := by
  let f w := lowerPartial a (P w)
  have h0 : ∀ w, 0≤f w := fun _ => le_max_right _ _
  have h1 : ∀ w, f w≤a := fun w => max_le (by linarith [nn w]) ha
  have law := (integrablePartial μ meas nn ha).integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall h0) (Filter.Eventually.of_forall h1)
  rw [law]
  let F (t : ℝ) := μ.real {w | t ≤ f w}
  have anti : Antitone F := fun _ _ hab => measureReal_mono (fun _ hw => hab.trans hw)
  have iF : IntegrableOn F (Ioc 0 a) := by
    apply ((integrableOn_const (C := (1:ℝ))).2 (Or.inr measure_Ioc_lt_top)).mono' anti.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)
  have ig : IntervalIntegrable (fun t : ℝ => (a+γ)-t) volume 0 a :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  calc
    _ ≤ ∫ t in Ioc 0 a, (a+γ)-t := by
      apply setIntegral_mono_on iF ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).1 ig) measurableSet_Ioc
      intro t ht
      have eq : {w | t≤f w} = {w | P w≤a-t} := by
        ext w; change t≤max (a-P w) 0 ↔ _
        rw [le_max_iff]; simp only [not_le.mpr ht.1, or_false,mem_setOf_eq]; constructor <;> intro h <;> linarith
      change μ.real {w | t≤f w} ≤ _
      rw [eq]
      linarith [margin (a-t) (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
    _ = _ := by
      have idint : IntervalIntegrable (fun t : ℝ => t) volume 0 a := continuous_id.intervalIntegrable _ _
      rw [← intervalIntegral.integral_of_le ha,intervalIntegral.integral_sub
        (intervalIntegrable_const (c := a+γ)) idint]
      simp [integral_id]; ring

/-- The data/split product law and the empirical split-fraction convention
used in R1 give exactly the same single-split probability. -/
theorem splitMarginal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0<k) (E : Ω → Fin k → Prop) (meas : ∀ i, MeasurableSet {ω | E ω i}) :
    (μ.prod (uniformSplit k)).real {w | E w.1 w.2} = splitProb μ E := by
  classical
  letI := uniformSplitProbability hk
  let s : Set (Ω × Fin k) := {w | E w.1 w.2}
  have hs : MeasurableSet s := by
    have hm : Measurable (fun w : Ω × Fin k => s.indicator (fun _ => (1:ℝ)) w) :=
      measurable_from_prod_countable fun i => by
        simpa [s,Set.indicator_apply] using
          (measurable_const.indicator (meas i) : Measurable ({ω | E ω i}.indicator (fun _ => (1:ℝ))))
    have eq : s = (fun w => s.indicator (fun _ => (1:ℝ)) w) ⁻¹' {1} := by
      ext w; by_cases h : w ∈ s <;> simp [h,Set.indicator_apply]
    rw [eq]; exact hm (MeasurableSet.singleton _)
  have ig : Integrable (s.indicator (1 : Ω × Fin k → ℝ)) (μ.prod (uniformSplit k)) :=
    (integrable_const (1:ℝ)).indicator hs
  rw [← integral_indicator_one (μ := μ.prod (uniformSplit k)) hs,integral_prod _ ig]
  unfold splitProb
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [uniformSplitIntegral]
  rfl

private theorem averagePartial {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (a : ℝ) :
    a-FiniteSplits.average x ≤ FiniteSplits.average (fun i => lowerPartial a (x i)) := by
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have id : a-FiniteSplits.average x = FiniteSplits.average (fun i => a-x i) := by
    unfold FiniteSplits.average
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp; ring
  rw [id]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => le_max_left (a-x i) 0)) (Nat.cast_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {k : ℕ}

private theorem positiveLevel (hk : 0<k) (P : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun w => P w i))
    (nn : ∀ w i, 0≤P w i) {a γ : ℝ} (ha : 0<a) (ha' : a<1)
    (margin : ∀ u, 0≤u → u<1 → splitProb μ (fun w i => P w i≤u) ≤ u+γ) :
    μ.real {w | merged (P w)≤a} ≤ a+2*γ := by
  letI := uniformSplitProbability hk
  let ν := μ.prod (uniformSplit k)
  let one (w : Ω × Fin k) := P w.1 w.2
  have hm : Measurable one := measurable_from_prod_countable meas
  have h := lowerPartialExpectation ν hm (fun w => nn w.1 w.2) ha.le (γ := γ) (fun u hu hu' => by
    rw [show ν.real {w | one w≤u} = splitProb μ (fun w i => P w i≤u) from
      splitMarginal μ hk _ (fun i => measurableSet_le (meas i) measurable_const)]
    exact margin u hu (hu'.trans_lt ha'))
  have hi := integrablePartial ν hm (fun w => nn w.1 w.2) ha.le
  rw [integral_prod _ hi] at h
  simp_rw [uniformSplitIntegral] at h
  let A (w : Ω) := FiniteSplits.average (fun i => lowerPartial a (P w i))
  have ia : Integrable A μ := by
    have m := hi.integral_prod_left
    simpa only [uniformSplitIntegral] using m
  have pos : ∀ w, 0≤A w := fun w => average_const_le hk 0 _ (fun _ => le_max_right _ _)
  have inclusion : {w | merged (P w)≤a} ⊆ {w | a/2≤A w} := by
    intro w hw
    have ha0 : 2*FiniteSplits.average (P w) ≤ a := ((min_le_iff.mp hw).resolve_left (not_le.mpr ha'))
    have H := averagePartial hk (P w) a
    change a/2 ≤ FiniteSplits.average _
    linarith
  have mark := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall pos) ia (a/2)
  have result := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) inclusion) (by linarith : 0≤a/2)).trans
    (mark.trans h)
  nlinarith only [result,ha]

/-- A uniformly selected split is marginally superuniform up to γ. Then twice
the empirical mean, capped at one, has rejection probability at most α+2γ,
without a dependence condition. The non-strict event allows atoms at α. -/
theorem mergedSize (hk : 0<k) (P : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun w => P w i))
    (nn : ∀ w i, 0≤P w i) {α γ : ℝ} (hγ : 0≤γ) (hα : 0≤α) (hα' : α≤1)
    (margin : ∀ u, 0≤u → u<1 → splitProb μ (fun w i => P w i≤u) ≤ u+γ) :
    μ.real {w | merged (P w)≤α} ≤ α+2*γ := by
  rcases hα'.lt_or_eq with h|rfl
  · rcases hα.lt_or_eq with pos|hz
    · exact positiveLevel μ hk P meas nn pos h margin
    · subst α
      by_contra! bad
      let r := μ.real {w | merged (P w)≤0}
      let t := min (1/2:ℝ) ((r-2*γ)/2)
      have tp : 0<t := lt_min (by norm_num) (by dsimp [r]; linarith)
      have small : t<1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have tail := positiveLevel μ hk P meas nn tp small margin
      have inc : r ≤ μ.real {w | merged (P w)≤t} := measureReal_mono (fun _ hw => hw.trans tp.le)
      linarith [min_le_right (1/2:ℝ) ((r-2*γ)/2)]
  · exact ((measureReal_mono (μ:=μ) (subset_univ _)).trans_eq measureReal_univ_eq_one).trans (by linarith)

/-- Exact finite-sample superuniformity of the merged p-value. The assumption
concerns the marginal law of a single uniformly selected split. -/
theorem mergedValid (hk : 0<k) (P : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun w => P w i))
    (nn : ∀ w i, 0≤P w i)
    (margin : ∀ u, 0≤u → u<1 → splitProb μ (fun w i => P w i≤u) ≤ u)
    {α : ℝ} (hα : 0≤α) (hα' : α≤1) : μ.real {w | merged (P w)≤α} ≤ α := by
  simpa only [mul_zero,add_zero] using mergedSize μ hk P meas nn (γ:=0) le_rfl hα hα'
    (fun u hu hu' => (margin u hu hu').trans_eq (add_zero u).symm)

/-- Strict marginal CDF control, as in R1, also gives the non-strict
calibration result. A cutoff arbitrarily close on the right includes ties. -/
theorem mergedSizeOfStrictMargin (hk : 0<k) (P : Ω → Fin k → ℝ)
    (meas : ∀ i, Measurable (fun w => P w i)) (nn : ∀ w i, 0≤P w i)
    {α γ : ℝ} (hγ : 0≤γ) (hα : 0≤α) (hα' : α≤1)
    (strict : ∀ u, 0<u → u<1 → splitProb μ (fun w i => P w i<u) ≤ u+γ) :
    μ.real {w | merged (P w)≤α} ≤ α+2*γ := by
  letI := uniformSplitProbability hk
  apply mergedSize μ hk P meas nn hγ hα hα'
  intro u hu hu'
  by_contra! bad
  let r := splitProb μ (fun w i => P w i≤u)
  let v := (u+min 1 (r-γ))/2
  have room : u < min 1 (r-γ) := lt_min hu' (by dsimp [r]; linarith)
  have uv : u<v := by dsimp [v]; linarith
  have v1 : v<1 := by dsimp [v]; linarith [min_le_left (1:ℝ) (r-γ)]
  have vt : v < r-γ := by dsimp [v]; linarith [min_le_right (1:ℝ) (r-γ)]
  have inc : r ≤ splitProb μ (fun w i => P w i<v) := by
    dsimp only [r]
    rw [← splitMarginal μ hk _ (fun i => measurableSet_le (meas i) measurable_const),
      ← splitMarginal μ hk _ (fun i => measurableSet_lt (meas i) measurable_const)]
    exact measureReal_mono (fun _ hw => lt_of_le_of_lt hw uv)
  linarith [strict v (hu.trans_lt uv) v1]

/-- Directional normal p-values under the paper's actual one-split signed R1
hypothesis. No condition on the spread of the p-values across splits is needed. -/
theorem normalMeanSize (hk : 0<k) (T : Ω → Fin k → ℝ)
    (meas : ∀ i, Measurable (fun w => T w i)) (d : MedianTests.Direction) {α γ : ℝ}
    (hα : 0≤α) (hα' : α≤1) (r1 : MedianTests.StrictCDFApprox μ Normal.cdf T γ) :
    μ.real {w | merged (fun i => Normal.cdf (d.stat T w i))≤α} ≤ α+2*γ := by
  have hγ : 0≤γ := (abs_nonneg _).trans (r1 0)
  apply mergedSizeOfStrictMargin μ hk _ (fun i => Normal.continuous_cdf.measurable.comp
    (d.measurable_stat T meas i)) (fun w i => Normal.cdf_nonneg _) hγ hα hα'
  intro u hu hu'
  exact MeanPValueStability.splitDirectionalR1 μ hk T meas r1 d hu hu'

/-- For a two-sided null, compute the Bonferroni p-value on each split
before merging. R1 incurs an error γ in each direction, hence 4γ after merging. -/
theorem normalTwoSidedMeanSize (hk : 0<k) (T : Ω → Fin k → ℝ)
    (meas : ∀ i, Measurable (fun w => T w i)) {α γ : ℝ}
    (hα : 0≤α) (hα' : α≤1) (r1 : MedianTests.StrictCDFApprox μ Normal.cdf T γ) :
    μ.real {w | merged (MeanPValueStability.bonferroni T w)≤α} ≤ α+4*γ := by
  have hγ : 0≤γ := (abs_nonneg _).trans (r1 0)
  have md (d : MedianTests.Direction) (i : Fin k) :
      Measurable (fun w => MeanPValueStability.directional d T w i) :=
    Normal.continuous_cdf.measurable.comp (d.measurable_stat T meas i)
  have mb (i : Fin k) : Measurable (fun w => MeanPValueStability.bonferroni T w i) :=
    measurable_const.mul ((md .direct i).min (md .reflected i))
  have nn (w : Ω) (i : Fin k) : 0≤MeanPValueStability.bonferroni T w i :=
    mul_nonneg (by norm_num) (le_min (Normal.cdf_nonneg _) (Normal.cdf_nonneg _))
  have h := mergedSizeOfStrictMargin μ hk (MeanPValueStability.bonferroni T) mb nn
    (γ := 2*γ) (by linarith) hα hα' (fun u hu hu' =>
      MeanPValueStability.splitBonferroniR1 μ hk T meas r1 hu (by linarith))
  linarith

end
end GenericML.MeanPValues
