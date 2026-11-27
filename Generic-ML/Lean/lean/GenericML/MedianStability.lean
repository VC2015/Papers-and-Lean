import GenericML.Prediction

/-! Stability of the split estimand, Lemma B.3. The outer integral is over the
data. At fixed data the average over one or two uniform splits is a finite sum. -/
open MeasureTheory Finset
namespace GenericML.FiniteSplits
noncomputable section

def central {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) : ℝ :=
  quantile hk x (1/2) (by norm_num) (by norm_num)

def deviation {k : ℕ} (x : Fin k → ℝ) (t : ℝ) := average (fun i => |x i-t|)

theorem medianMinimizesDeviation {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) :
    deviation x (central hk x) ≤ deviation x t := by
  classical
  let q := central hk x
  have ranks := quantileRanks hk x (1/2) (by norm_num) (by norm_num)
  change fraction (fun i => x i < q) ≤ 1/2 ∧ fraction (fun i => q < x i) ≤ 1-1/2 at ranks
  have side (P : Fin k → Prop) {d : ℝ} (hd : 0 ≤ d) (small : fraction P ≤ 1/2)
      (step : ∀ i, |x i-q|+d ≤ |x i-t|+2*d*(if P i then (1:ℝ) else 0)) :
      deviation x q ≤ deviation x t := by
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have h := div_le_div_of_nonneg_right (sum_le_sum (s := (univ : Finset (Fin k)))
      (fun i _ => step i)) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, add_div, mul_comm (k:ℝ) d, mul_div_cancel_right₀ _ hk', mul_div_assoc] at h
    change deviation x q + d ≤ deviation x t + 2*d*fraction P at h
    nlinarith [mul_nonneg hd (sub_nonneg.mpr small)]
  change deviation x q ≤ _
  by_cases ht : q ≤ t
  · apply side (fun i => q < x i) (d := t-q) (sub_nonneg.mpr ht) (by linarith [ranks.2])
    intro i
    by_cases hi : q < x i
    · simp only [if_pos hi,mul_one]
      have a := abs_sub_le (x i) t q
      rw [abs_of_nonneg (sub_nonneg.mpr ht)] at a
      linarith
    · have hx := le_of_not_gt hi
      simp only [if_neg hi,mul_zero,add_zero,abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr (hx.trans ht))]
      linarith
  · have ht' := le_of_not_ge ht
    apply side (fun i => x i < q) (d := q-t) (sub_nonneg.mpr ht') ranks.1
    intro i
    by_cases hi : x i < q
    · simp only [if_pos hi,mul_one]
      have a := abs_sub_le (x i) t q
      rw [abs_of_nonpos (sub_nonpos.mpr ht')] at a
      linarith
    · have hx := le_of_not_gt hi
      simp only [if_neg hi,mul_zero,add_zero,abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr (ht'.trans hx))]
      linarith

theorem average_const_le {k : ℕ} (hk : 0 < k) (c : ℝ) (v : Fin k → ℝ) (h : ∀ i, c ≤ v i) :
    c ≤ average v := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply (le_div_iff₀ hk').2
  simpa [mul_comm] using sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => h i)

def pairedDeviation {k : ℕ} (x : Fin k → ℝ) := average (fun j => deviation x (x j))

/-- The pointwise inequalities hold conditional on the observed data. -/
theorem medianStability {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) :
    deviation x (central hk x) ≤ min (pairedDeviation x) (deviation x t) := by
  exact le_min (average_const_le hk _ _ (fun j => medianMinimizesDeviation hk x (x j)))
    (medianMinimizesDeviation hk x t)

theorem expectedMedianStability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (hk : 0 < k) (x : Ω → Fin k → ℝ) (t : ℝ)
    (im : Integrable (fun ω => deviation (x ω) (central hk (x ω))) μ)
    (ip : Integrable (fun ω => pairedDeviation (x ω)) μ)
    (it : Integrable (fun ω => deviation (x ω) t) μ) :
    (∫ ω, deviation (x ω) (central hk (x ω)) ∂μ) ≤
      min (∫ ω,pairedDeviation (x ω) ∂μ) (∫ ω,deviation (x ω) t ∂μ) := by
  exact le_min (integral_mono im ip (fun ω => (medianStability hk (x ω) t).trans (min_le_left _ _)))
    (integral_mono im it (fun ω => (medianStability hk (x ω) t).trans (min_le_right _ _)))

/-- Markov's inequality in exactly the two-stage split experiment. -/
theorem splitDeviationTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (x : Ω → Fin k → ℝ) (scale h : ℝ)
    (hs : 0 ≤ scale) (hh : 0 < h)
    (im : Integrable (fun ω => deviation (x ω) (central hk (x ω))) μ)
    (meas : ∀ i, MeasurableSet {ω | h < scale * |x ω i-central hk (x ω)|})
    (mean : scale * (∫ ω, deviation (x ω) (central hk (x ω)) ∂μ) ≤ h^2) :
    splitProb μ (fun ω i => h < scale * |x ω i-central hk (x ω)|) ≤ h := by
  classical
  let E := fun ω (i : Fin k) => h < scale * |x ω i-central hk (x ω)|
  have hp := integrable_fraction μ E meas
  have bound (ω : Ω) : h*fraction (E ω) ≤ scale*deviation (x ω) (central hk (x ω)) := by
    unfold fraction deviation average
    rw [← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    apply sum_le_sum
    intro i _
    by_cases he : E ω i
    · simpa [he] using le_of_lt he
    · simp [he, mul_nonneg hs (abs_nonneg _)]
  have integ := integral_mono (hp.const_mul h) (im.const_mul scale) bound
  simp only [integral_const_mul] at integ
  change (∫ ω,fraction (E ω) ∂μ) ≤ h
  nlinarith

/-- The rate assumption of Lemma B.3 combines the preceding two score
stability bounds. Both comparisons use the same random split distribution. -/
theorem medianTargetRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (x : Ω → Fin k → ℝ) (t : ℝ)
    (im : Integrable (fun ω => deviation (x ω) (central hk (x ω))) μ)
    (ip : Integrable (fun ω => pairedDeviation (x ω)) μ)
    (it : Integrable (fun ω => deviation (x ω) t) μ)
    {C R R' δ : ℝ} (n : ℕ) (hC : 0 ≤ C) (hδ : 0<δ)
    (estimate : (∫ ω,deviation (x ω) t ∂μ) ≤ C*R)
    (algorithm : (∫ ω,pairedDeviation (x ω) ∂μ) ≤ C*R')
    (rate : Real.sqrt n*C*min R' R ≤ δ)
    (meas : ∀ i, MeasurableSet {ω | Real.sqrt δ < Real.sqrt n * |x ω i-central hk (x ω)|}) :
    splitProb μ (fun ω i => Real.sqrt δ < Real.sqrt n*|x ω i-central hk (x ω)|) ≤ Real.sqrt δ := by
  apply splitDeviationTail μ hk x (Real.sqrt n) (Real.sqrt δ) (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hδ) im meas
  rw [Real.sq_sqrt hδ.le]
  have h := expectedMedianStability μ hk x t im ip it
  have both : min (∫ ω,pairedDeviation (x ω) ∂μ) (∫ ω,deviation (x ω) t ∂μ) ≤ C*min R' R := by
    rw [mul_min_of_nonneg _ _ hC]
    exact min_le_min algorithm estimate
  calc
    _ ≤ Real.sqrt n*(C*min R' R) := mul_le_mul_of_nonneg_left (h.trans both) (Real.sqrt_nonneg _)
    _ ≤ δ := by rwa [← mul_assoc]

/-- A small target error and a tight reciprocal standard error imply R3.
The threshold is the product of bounds on the two factors. -/
theorem studentizedTargetTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (x se : Ω → Fin k → ℝ) (s h M : ℝ) (hs : 0<s)
    (positive : ∀ ω i, 0 < se ω i)
    (m1 : ∀ i, MeasurableSet {ω | h < s*|x ω i-central hk (x ω)|})
    (m2 : ∀ i, MeasurableSet {ω | M < 1/(s*se ω i)})
    (m3 : ∀ i, MeasurableSet {ω | h*M < |x ω i-central hk (x ω)|/se ω i}) :
    splitProb μ (fun ω i => h*M < |x ω i-central hk (x ω)|/se ω i) ≤
    splitProb μ (fun ω i => h < s*|x ω i-central hk (x ω)|) +
      splitProb μ (fun ω i => M < 1/(s*se ω i)) := by
  unfold splitProb
  rw [← integral_add (integrable_fraction μ _ m1) (integrable_fraction μ _ m2)]
  apply integral_mono (integrable_fraction μ _ m3)
    ((integrable_fraction μ _ m1).add (integrable_fraction μ _ m2))
  intro ω
  apply fraction_union
  intro i bad
  by_cases he : h < s*|x ω i-central hk (x ω)|
  · exact Or.inl he
  right
  by_contra! notbig
  have bound := mul_le_mul (le_of_not_gt he) notbig
    (div_nonneg zero_le_one (mul_nonneg hs.le (positive ω i).le)) (le_trans (mul_nonneg hs.le (abs_nonneg _)) (le_of_not_gt he))
  have id : s*|x ω i-central hk (x ω)| *(1/(s*se ω i)) =
      |x ω i-central hk (x ω)|/se ω i := by
    field_simp [hs.ne',(positive ω i).ne']
    ring
  exact (not_lt_of_ge (id ▸ bound)) bad

end
end GenericML.FiniteSplits
