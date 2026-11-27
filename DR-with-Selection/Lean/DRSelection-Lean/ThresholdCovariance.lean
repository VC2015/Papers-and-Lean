import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
noncomputable section
namespace DRSelection.ThresholdCovariance

/-- The threshold indicator with its value at the fixed origin subtracted. -/
private def D (z t : ℝ) : ℝ :=
  (if z ≤ t then 1 else 0) - (if (0:ℝ) ≤ t then 1 else 0)

private theorem D_pos {z : ℝ} (hz : 0 ≤ z) : D z = -((Ico 0 z).indicator (fun _ => (1:ℝ))) := by
  funext t
  simp only [D, Pi.neg_apply, Set.indicator, Set.mem_Ico]
  split_ifs <;> simp_all <;> linarith

private theorem D_neg {z : ℝ} (hz : z ≤ 0) : D z = (Ico z 0).indicator (fun _ => (1:ℝ)) := by
  funext t
  simp only [D, Set.indicator, Set.mem_Ico]
  split_ifs <;> simp_all <;> linarith

private theorem intD (z : ℝ) : Integrable (D z) volume := by
  rcases le_total 0 z with h|h
  · rw [D_pos h]
    apply Integrable.neg
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const.mpr (Or.inr (Real.volume_Ico.trans_lt ENNReal.ofReal_lt_top))
  · rw [D_neg h]
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const.mpr (Or.inr (Real.volume_Ico.trans_lt ENNReal.ofReal_lt_top))

private theorem integral_D (z : ℝ) : (∫ t, D z t) = -z := by
  rcases le_total 0 z with h|h
  · simp only [D_pos h, Pi.neg_apply, integral_neg, integral_indicator_const (1:ℝ) measurableSet_Ico,
      Real.volume_real_Ico_of_le h, sub_zero, smul_eq_mul, mul_one]
  · rw [D_neg h, integral_indicator_const (1:ℝ) measurableSet_Ico, Real.volume_real_Ico_of_le h, zero_sub, smul_eq_mul, mul_one]

private theorem integral_normD (z : ℝ) : (∫ t, ‖D z t‖) = ‖z‖ := by
  rcases le_total 0 z with h|h
  · rw [D_pos h]
    simp only [Pi.neg_apply, norm_neg, Real.norm_eq_abs, abs_of_nonneg h]
    conv_lhs => arg 2; intro x; rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
    rw [integral_indicator_const (1:ℝ) measurableSet_Ico, Real.volume_real_Ico_of_le h, sub_zero, smul_eq_mul, mul_one]
  · rw [D_neg h]
    simp only [Real.norm_eq_abs, abs_of_nonpos h]
    conv_lhs => arg 2; intro x; rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
    rw [integral_indicator_const (1:ℝ) measurableSet_Ico, Real.volume_real_Ico_of_le h, zero_sub, smul_eq_mul, mul_one]

/-- The integrated indicator-covariance identity, (A.21), in centered form:
`X` is the centered second variable. Integrability of the product is explicit. -/
theorem centered_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z X : Ω → ℝ} (hZ : Measurable Z) (hX : Measurable X) (hi : Integrable X μ)
    (hZX : Integrable (fun w => Z w * X w) μ) (hc : (∫ w, X w ∂μ)=0) :
    (∫ w, Z w * X w ∂μ) =
      -(∫ t, ∫ w, (if Z w ≤ t then (1:ℝ) else 0) * X w ∂μ) := by
  let F (w : Ω) (t : ℝ) := D (Z w) t * X w
  have hm : Measurable (Function.uncurry F) := by
    exact (((measurable_const.ite (measurableSet_le (hZ.comp measurable_fst) measurable_snd)
      measurable_const).sub (measurable_const.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const)).mul (hX.comp measurable_fst))
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact Filter.Eventually.of_forall fun w => (intD (Z w)).mul_const (X w)
    · change Integrable (fun w => ∫ t, ‖D (Z w) t * X w‖) μ
      simp only [norm_mul, integral_mul_const, integral_normD]
      simpa only [norm_mul] using hZX.norm
  have innerW (t : ℝ) : (∫ w, F w t ∂μ) = ∫ w, (if Z w ≤ t then (1:ℝ) else 0)*X w ∂μ := by
    have hfun : Integrable (fun w => (if Z w ≤ t then (1:ℝ) else 0)*X w) μ := by
      convert hi.indicator (s := {w | Z w ≤ t}) (measurableSet_le hZ measurable_const) using 1
      ext w
      by_cases hw : Z w ≤ t <;> simp [hw, Set.indicator]
    simp only [F, D, sub_mul, integral_sub hfun (hi.const_mul _), integral_const_mul, hc,
      mul_zero, sub_zero]
  have innerT (w : Ω) : (∫ t, F w t) = -(Z w * X w) := by
    simp only [F, integral_mul_const, integral_D, neg_mul]
  have swap := integral_integral_swap hF
  simp only [innerT,innerW,integral_neg] at swap
  exact (neg_eq_iff_eq_neg.mp swap)

/-- Covariance with the second variable centered. -/
def cov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z X : Ω → ℝ) : ℝ :=
  ∫ w, Z w * (X w - ∫ w', X w' ∂μ) ∂μ

/-- Equation (A.21) for integrable variables with integrable product. -/
theorem covariance_as_threshold_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z X : Ω → ℝ}
    (hZ : Measurable Z) (hX : Measurable X) (hiZ : Integrable Z μ) (hiX : Integrable X μ)
    (hZX : Integrable (fun w => Z w * X w) μ) :
    cov μ Z X = -(∫ t, cov μ (fun w => if Z w ≤ t then 1 else 0) X) := by
  apply centered_integral hZ (hX.sub measurable_const) (hiX.sub (integrable_const _))
  · simpa only [mul_sub] using hZX.sub (hiZ.mul_const (∫ w, X w ∂μ))
  · rw [integral_sub hiX (integrable_const _), integral_const]
    simp

/-- Equation (A.20). The integrals of indicator functions are the marginal
and joint probabilities. The indicator of the event may be multiplied by
an integrable variable without any moment assumption on the event's index. -/
theorem event_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    {X : Ω → ℝ} (hX : Measurable X) (hiX : Integrable X μ) :
    cov μ (A.indicator (fun _ => 1)) X =
      -(∫ t, μ.real (A ∩ {w | X w ≤ t}) - μ.real A * μ.real {w | X w ≤ t}) := by
  let h := A.indicator (fun _ => (1:ℝ))
  have hm : Measurable h := measurable_const.indicator hA
  have hi : Integrable h μ := (integrable_const (1:ℝ)).indicator hA
  have mean_ind (s : Set Ω) (hs : MeasurableSet s) :
      (∫ w, s.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real s := by
    simp only [integral_indicator_const _ hs, smul_eq_mul, mul_one]
  have hp : Integrable (fun w => X w * h w) μ := by
    convert hiX.indicator hA using 1
    ext w
    by_cases hw : w ∈ A <;> simp [h, Set.indicator,hw]
  have tr := covariance_as_threshold_integral hX hm hiX hi hp
  have symm : cov μ h X = cov μ X h := by
    unfold cov
    simp only [mul_sub, integral_sub (show Integrable (fun w => h w * X w) μ by
      simpa only [mul_comm] using hp) (hi.mul_const _), integral_sub hp (hiX.mul_const _),
      integral_mul_const]
    simp only [mul_comm]
  change cov μ h X = _
  rw [symm, tr]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let B := {w | X w ≤ t}
  have hB : MeasurableSet B := measurableSet_le hX measurable_const
  let b := B.indicator (fun _ => (1:ℝ))
  have ib : Integrable b μ := (integrable_const (1:ℝ)).indicator hB
  have mulb : (fun w => b w * h w) = (A ∩ B).indicator (fun _ => (1:ℝ)) := by
    funext w
    by_cases ha : w ∈ A <;> by_cases hb : w ∈ B <;> simp [h,b,Set.indicator,ha,hb]
  have ip : Integrable (fun w => b w*h w) μ := by
    rw [mulb]
    exact (integrable_const (1:ℝ)).indicator (hA.inter hB)
  change cov μ b h = μ.real (A ∩ B) - μ.real A * μ.real B
  unfold cov
  simp only [mul_sub, integral_sub ip (ib.mul_const _), integral_mul_const, mulb]
  rw [mean_ind _ (hA.inter hB), mean_ind A hA, mean_ind B hB, mul_comm]

end DRSelection.ThresholdCovariance
