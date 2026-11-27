import PlackettBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian.Plackett

theorem jointPdf_tendsto_atBot (m r : ℝ) : Tendsto (fun v => jointPdf m v r) atBot (𝓝 0) := by
  apply squeeze_zero (g := fun v => pdf v * ((Real.sqrt (2 * Real.pi))⁻¹ / scale r))
  · intro v
    exact div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (Real.sqrt_nonneg _)
  · intro v
    rw [jointPdf, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pdf_le_inv_sqrt_two_pi _) (Real.sqrt_nonneg _))
        (gaussianPDFReal_nonneg _ _ _)
  · simpa using pdf_tendsto_atBot.mul_const ((Real.sqrt (2 * Real.pi))⁻¹ / scale r)

private theorem pdf_continuous : Continuous pdf := by
  unfold pdf
  rw [gaussianPDFReal_def]
  fun_prop

/-- Plackett's formula for the Gaussian lower orthant constructed from two independent normals. -/
theorem curve_hasDerivAt (m c r : ℝ) (hr : |r| < 1)
    : HasDerivAt (curve m c) (jointPdf m c r) r := by
  obtain ⟨ε,hε,g,hg,hlocal⟩ := local_dominated m r hr
  let F := fun t v => pdf v * Phi (idx m v t)
  let F' := fun t v => dIntegrand m v t
  have hidx (t : ℝ) : Continuous (fun v => idx m v t) := by unfold idx; fun_prop
  have hF (t : ℝ) : Continuous (F t) := pdf_continuous.mul (phi_continuous.comp (hidx t))
  have hFd : Continuous (F' r) := by
    apply ((pdf_continuous.mul (pdf_continuous.comp (hidx r))).mul _)
    fun_prop
  have hfi : Integrable (F r) := by
    apply (integrable_gaussianPDFReal 0 1).mono' (hF r).aestronglyMeasurable
    filter_upwards with v
    change ‖gaussianPDFReal 0 1 v * Phi (idx m v r)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 _) (phi_mem_unit _).1)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 v) (phi_mem_unit _).2
  obtain ⟨hdi,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Iic c)) (F := F) (F' := F') hε
    (.of_forall fun t => (hF t).aestronglyMeasurable) hfi.integrableOn hFd.aestronglyMeasurable
    (.of_forall fun v t ht => (hlocal t ht).2 v) hg.integrableOn
    (.of_forall fun v t ht => corr_density_deriv m v t (hlocal t ht).1)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (a := c) (fun v _ => coordinate_density_deriv m v r hr) hdi
    (jointPdf_tendsto_atBot m r)
  rw [sub_zero] at hftc
  change HasDerivAt _ (∫ v in Iic c, dIntegrand m v r) r at hd
  rw [hftc] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hr] with t ht
  exact (curve_eq_phi2 _ _ _ ht).trans (conditional_integral_eq m c t)
/-- The density integrates to the change in orthant probability, including at either singular endpoint. -/
theorem integral_jointPdf (m c a b : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    ∫ r in a..b, jointPdf m c r = curve m c b - curve m c a := by
  have hd (x : ℝ) (hx : x ∈ Ioo (min a b) (max a b)) :
      HasDerivAt (curve m c) (jointPdf m c x) x :=
    curve_hasDerivAt m c x (abs_lt.mpr
      ⟨(le_min ha.1 hb.1).trans_lt hx.1,hx.2.trans_le (max_le ha.2 hb.2)⟩)
  have hn (x : ℝ) (_ : x ∈ Ioo (min a b) (max a b)) : 0 ≤ jointPdf m c x :=
    div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (Real.sqrt_nonneg _)
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right (curve_continuous m c).continuousOn
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (intervalIntegral.intervalIntegrable_deriv_of_nonneg (curve_continuous m c).continuousOn hd hn)

end DRSelection.Gaussian.Plackett
