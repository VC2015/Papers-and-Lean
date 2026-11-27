import GaussianIdentification

open MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace DRSelection.Gaussian

/-- The linear envelope needed for differentiation with respect to correlation
has finite integral against Lebesgue measure. -/
theorem integrable_pdf_mul_abs :
    Integrable (fun v : ℝ => gaussianPDFReal 0 1 v * |v|) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))).norm
  have hc := h.const_mul (Real.sqrt (2*Real.pi))⁻¹
  apply hc.congr
  filter_upwards with v
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [show -(1 / 2 : ℝ) * v^2 = -(v^2) / 2 by ring]
  ring

theorem pdf_le_inv_sqrt_two_pi (v : ℝ) :
    gaussianPDFReal 0 1 v ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

theorem pdf_tendsto_atBot : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => v^2) atBot atTop := by
    have hneg := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using hneg
  have he := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp h).atBot_div_const (by norm_num : (0:ℝ) < 2))
  simpa only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Function.comp_def, mul_zero] using
    he.const_mul (Real.sqrt (2*Real.pi))⁻¹

end DRSelection.Gaussian
