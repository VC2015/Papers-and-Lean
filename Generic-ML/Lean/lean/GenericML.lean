import GenericML.Prediction
import GenericML.Risk
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Bounds used in Theorem 4.1 of Chernozhukov, Demirer, Duflo and Fernández-Val. -/
open MeasureTheory Set Filter
namespace GenericML

/-- The two middle order statistics may coincide. The CDF shape conditions hold
for the normal CDF. Convexity is used only after locating both endpoints. -/
theorem centralMedian_lt_cutoff {F : ℝ → ℝ} (mono : StrictMono F)
    (nonneg : ∀ x, 0 ≤ F x) (atZero : F 0 = 1 / 2)
    (convexLeft : ConvexOn ℝ (Iic 0) F)
    {a b z u : ℝ} (ordered : a ≤ b) (cutoff : F z = u) (small : u < 1 / 4)
    (reject : (F a + F b) / 2 < u) : (a + b) / 2 < z := by
  have hb : b < 0 := by
    by_contra! h
    have := mono.monotone h
    linarith [nonneg a]
  have hJ := convexLeft.2 (show a ∈ Iic (0 : ℝ) from ordered.trans hb.le)
    (show b ∈ Iic (0 : ℝ) from hb.le)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at hJ
  have mid : (1/2 : ℝ)*a + (1/2)*b = (a+b)/2 := by ring
  rw [mid] at hJ
  apply mono.lt_iff_lt.mp
  linarith

/-- Counting at least half the observations below a cutoff for the central
median of an ordered sample of length 2m. An odd sample can be doubled by
repeating each observation; this preserves the central median and the fraction. -/
theorem halfCount_of_centralMedian {m : ℕ} (hm : 0 < m) {p : ℕ → ℝ}
    (ordered : Monotone p) {u : ℝ} (reject : (p (m-1) + p m)/2 < u) :
    m ≤ ((Finset.range (2*m)).filter (fun i => p i < u)).card := by
  classical
  have hmid : p (m-1) < u := by
    have := ordered (Nat.sub_le m 1)
    linarith
  have hsub : Finset.range m ⊆ (Finset.range (2*m)).filter (fun i => p i < u) := by
    intro i hi
    have h : i < m := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (ordered (show i ≤ m-1 by omega)).trans_lt hmid⟩
  simpa using Finset.card_le_card hsub

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- For equally weighted splits, the mean fraction of rejecting splits is the
average of their marginal rejection probabilities. No independence is required. -/
theorem expectedSplitFraction {ι : Type*} [Fintype ι] (event : ι → Set Ω)
    (meas : ∀ i, MeasurableSet (event i)) :
    (∫ x, (∑ i, (event i).indicator (fun _ : Ω => (1 : ℝ)) x) /
      (Fintype.card ι : ℝ) ∂μ) =
      (∑ i, μ.real (event i)) / (Fintype.card ι : ℝ) := by
  rw [integral_div, integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    simpa using (integral_indicator_const (μ := μ) (1 : ℝ) (meas i))
  · intro i _
    exact (integrable_const (1 : ℝ)).indicator (meas i)

/-- Integrating the median's half-count property gives Part (i). The mean
fraction of rejecting splits is the rejection probability of a uniform split. -/
theorem doubledMedianBound {fraction p : Ω → ℝ} {u err : ℝ}
    (integrable : Integrable fraction μ) (nonneg : 0 ≤ᵐ[μ] fraction)
    (halfCount : ∀ x, p x < u → 1/2 ≤ fraction x)
    (singleSplit : (∫ x, fraction x ∂μ) ≤ u + err) :
    μ.real {x | p x < u} ≤ 2*u + 2*err := by
  have h := mul_meas_ge_le_integral_of_nonneg nonneg integrable (1/2 : ℝ)
  have hs : {x | p x < u} ⊆ {x | 1/2 ≤ fraction x} := fun x hx => halfCount x hx
  have hm := measureReal_mono (μ := μ) hs
  linarith

/-- The rejection probability of the computed empirical median, given a one-split
bound at the same threshold. This applies to either tail and any finite split count. -/
theorem empiricalMedianSize {k : ℕ} (hk : 0 < k) (p : Ω → Fin k → ℝ) {u e : ℝ}
    (meas : ∀ i, MeasurableSet {ω | p ω i < u})
    (single : FiniteSplits.splitProb μ (fun ω i => p ω i < u) ≤ u+e) :
    μ.real {ω | FiniteSplits.quantile hk (p ω) (1/2) (by norm_num) (by norm_num) < u}
      ≤ 2*u+2*e := by
  classical
  apply doubledMedianBound μ (fraction := fun ω => FiniteSplits.fraction (fun i => p ω i < u))
      (FiniteSplits.integrable_fraction μ _ meas) _ _ single
  · filter_upwards with ω
    unfold FiniteSplits.fraction FiniteSplits.average
    apply div_nonneg _ (Nat.cast_nonneg k)
    exact Finset.sum_nonneg (fun i _ => by split <;> norm_num)
  · intro ω reject
    let m := FiniteSplits.quantile hk (p ω) (1/2) (by norm_num) (by norm_num)
    have h := FiniteSplits.fraction_union (P := fun _ : Fin k => True)
      (Q := fun i => p ω i < u) (R := fun i => m < p ω i)
      (by intro i _; by_cases h : p ω i < u; exact Or.inl h
          exact Or.inr (lt_of_lt_of_le reject (le_of_not_gt h)))
    rw [FiniteSplits.fraction_all hk] at h
    have r := (FiniteSplits.quantileRanks hk (p ω) (1/2) (by norm_num) (by norm_num)).2
    change FiniteSplits.fraction (fun i => m < p ω i) ≤ 1 - 1/2 at r
    linarith

/-- The sharp one-sided bound with both middle order statistics supplied. -/
theorem concentratedMedianBound {F : ℝ → ℝ} (mono : StrictMono F)
    (nonneg : ∀ x, 0 ≤ F x) (atZero : F 0 = 1/2)
    (convexLeft : ConvexOn ℝ (Iic 0) F)
    {a b : Ω → ℝ} (ordered : ∀ x, a x ≤ b x)
    {z u single errNorm errMed : ℝ} (cutoff : F z = u) (small : u < 1/4)
    (r1 : single ≤ u + errNorm)
    (r2 : μ.real {x | (a x + b x)/2 < z} ≤ single + errMed) :
    μ.real {x | (F (a x) + F (b x))/2 < u} ≤ u + errNorm + errMed := by
  have hs : {x | (F (a x) + F (b x))/2 < u} ⊆ {x | (a x + b x)/2 < z} :=
    fun x hx => centralMedian_lt_cutoff mono nonneg atZero convexLeft (ordered x) cutoff small hx
  linarith [measureReal_mono (μ := μ) hs]

omit [IsProbabilityMeasure μ] in
/-- Bonferroni for twice the smaller directional p-value. The threshold u
is half the two-sided level, and the marginal errors add. -/
theorem twoSidedBound {p q : Ω → ℝ} {u e₁ e₂ : ℝ}
    (hp : μ.real {x | p x < u} ≤ u + e₁)
    (hq : μ.real {x | q x < u} ≤ u + e₂) :
    μ.real {x | 2 * min (p x) (q x) < 2*u} ≤ 2*u + e₁ + e₂ := by
  have sets : {x | 2 * min (p x) (q x) < 2*u} =
      {x | p x < u} ∪ {x | q x < u} := by
    ext x
    change 2 * min (p x) (q x) < 2*u ↔ p x < u ∨ q x < u
    rw [mul_lt_mul_left (by norm_num : (0:ℝ) < 2), min_lt_iff]
  rw [sets]
  linarith [measureReal_union_le (μ := μ) {x | p x < u} {x | q x < u}]

/-- One tail of Theorem 4.2. A miss of the aggregated endpoint requires a miss
of the split-specific interval or a split endpoint strictly below the aggregate. -/
theorem predictionLowerTail {target endpoint aggregate : Ω → ℝ} {splitErr rankErr : ℝ}
    (single : μ.real {x | target x < endpoint x} ≤ splitErr)
    (rank : μ.real {x | endpoint x < aggregate x} ≤ rankErr) :
    μ.real {x | target x < aggregate x} ≤ splitErr + rankErr := by
  have hs : {x | target x < aggregate x} ⊆
      {x | target x < endpoint x} ∪ {x | endpoint x < aggregate x} := by
    intro x hx
    change target x < aggregate x at hx
    rcases lt_or_ge (target x) (endpoint x) with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt h hx)
  linarith [measureReal_mono (μ := μ) hs,
    measureReal_union_le (μ := μ) {x | target x < endpoint x} {x | endpoint x < aggregate x}]

/-- The upper tail follows by changing signs. -/
theorem predictionUpperTail {target endpoint aggregate : Ω → ℝ} {splitErr rankErr : ℝ}
    (single : μ.real {x | endpoint x < target x} ≤ splitErr)
    (rank : μ.real {x | aggregate x < endpoint x} ≤ rankErr) :
    μ.real {x | aggregate x < target x} ≤ splitErr + rankErr := by
  simpa only [neg_lt_neg_iff] using
    (predictionLowerTail μ (target := fun x => -target x)
      (endpoint := fun x => -endpoint x) (aggregate := fun x => -aggregate x)
      (splitErr := splitErr) (rankErr := rankErr)
      (by simpa only [neg_lt_neg_iff] using single)
      (by simpa only [neg_lt_neg_iff] using rank))

end GenericML
