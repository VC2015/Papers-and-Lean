import PlackettPointwise
import GaussianEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian.Plackett

private theorem continuous_pdf : Continuous pdf :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_pdf x).continuousAt

private theorem integrand_cont (m r : ℝ) :
    Continuous (fun v => pdf v * Phi (idx m v r)) := by
  apply continuous_pdf.mul (phi_continuous.comp _)
  unfold idx
  fun_prop

private theorem integrand_integrable (m r : ℝ) :
    Integrable (fun v => pdf v * Phi (idx m v r)) := by
  apply (integrable_gaussianPDFReal 0 1).mono' (integrand_cont m r).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ pdf v from gaussianPDFReal_nonneg 0 1 _) (phi_mem_unit _).1)]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 v) (phi_mem_unit _).2

/-- Differentiating the selection cutoff exposes the corresponding conditional-normal
probability, multiplied by its marginal density. -/
theorem selection_cutoff_deriv (m c r : ℝ) (hr : |r| < 1) :
    HasDerivAt (fun t => curve m t r) (pdf c * Phi (idx m c r)) c := by
  apply (hasDerivAt_tail (integrand_cont m r) (integrand_integrable m r) c).congr_of_eventuallyEq
  exact .of_forall fun t => (curve_eq_phi2 m t r hr).trans (conditional_integral_eq m t r)

/-- Either coordinate ordering gives the same joint normal density. -/
theorem jointPdf_swap (m v r : ℝ) (hr : |r| < 1) :
    jointPdf m v r = jointPdf v m r := by
  have exponent : -(v^2)/2 + -(idx m v r)^2/2 =
       -(m^2)/2 + -(idx v m r)^2/2 := by
    dsimp [idx]
    field_simp [(scale_pos hr).ne']
    linear_combination (2*m^2-2*v^2) * scale_sq hr
  have hpdf (x : ℝ) : pdf x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2)/2) := by
    simp [pdf,gaussianPDFReal]
  unfold jointPdf
  simp only [hpdf]
  rw [mul_mul_mul_comm, mul_mul_mul_comm ((Real.sqrt (2*Real.pi))⁻¹) (Real.exp (-(m^2)/2)),
    ← Real.exp_add, ← Real.exp_add, exponent]

private theorem hasDerivAt_idx_first (m v r : ℝ) :
    HasDerivAt (fun t => idx t v r) (1/scale r) m := by
  simpa [idx] using (((hasDerivAt_id m).sub_const (r*v)).div_const (scale r))

private theorem integral_jointPdf (m c r : ℝ) (hr : |r| < 1)
    (hint : IntegrableOn (fun v => jointPdf m v r) (Iic c)) :
    ∫ v in Iic c, jointPdf m v r = pdf m * Phi (idx c m r) := by
  let H := fun v => pdf m * Phi (idx v m r)
  have hH (v : ℝ) : HasDerivAt H (jointPdf m v r) v := by
    rw [jointPdf_swap m v r hr]
    apply (((hasDerivAt_phi _).comp v (hasDerivAt_idx_first v m r)).const_mul (pdf m)).congr_deriv
    unfold jointPdf
    ring
  have hlimidx : Tendsto (fun v => idx v m r) atBot atBot := by
    simpa [idx,sub_eq_add_neg] using (tendsto_atBot_add_const_right atBot (-(r*m)) tendsto_id).atBot_div_const (scale_pos hr)
  have hlim : Tendsto H atBot (𝓝 0) := by
    simpa [H] using (phi_atBot.comp hlimidx).const_mul (pdf m)
  simpa [H] using integral_Iic_of_hasDerivAt_of_tendsto' (fun v _ => hH v) hint hlim

/-- The outcome-cutoff derivative is the analogous conditional-normal expression
with the two cutoffs interchanged. -/
theorem outcome_cutoff_deriv (m c r : ℝ) (hr : |r| < 1) :
    HasDerivAt (fun t => curve t c r) (pdf m * Phi (idx c m r)) m := by
  let F := fun t v => pdf v * Phi (idx t v r)
  let G := fun t v => jointPdf t v r
  let C := (Real.sqrt (2 * Real.pi))⁻¹ / scale r
  have hpdf (x : ℝ) : 0 ≤ pdf x := gaussianPDFReal_nonneg _ _ _
  have hg (t : ℝ) : Continuous (G t) := by
    apply ((continuous_pdf.mul (continuous_pdf.comp _)).div_const _)
    dsimp [idx]; fun_prop
  have bound (t v : ℝ) : ‖G t v‖ ≤ pdf v * C := by
    dsimp [G,C,jointPdf]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hpdf _) (hpdf _)) (scale_pos hr).le),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pdf_le_inv_sqrt_two_pi _)
       (scale_pos hr).le) (hpdf _)
  have hpartial (t v : ℝ) : HasDerivAt (fun s => F s v) (G t v) t := by
    apply (((hasDerivAt_phi _).comp t (hasDerivAt_idx_first t v r)).const_mul (pdf v)).congr_deriv
    dsimp [G,jointPdf]; ring
  obtain ⟨hint,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Iic c)) (F := F) (F' := G) (x₀ := m) (zero_lt_one' ℝ)
    (.of_forall fun t => (integrand_cont t r).aestronglyMeasurable) (integrand_integrable m r).integrableOn
    (hg m).aestronglyMeasurable (.of_forall fun v t _ => bound t v)
    ((integrable_gaussianPDFReal 0 1).mul_const C).integrableOn (.of_forall fun v t _ => hpartial t v)
  change HasDerivAt _ (∫ v in Iic c, jointPdf m v r) m at hd
  rw [integral_jointPdf m c r hr hint] at hd
  apply hd.congr_of_eventuallyEq
  exact .of_forall fun t => (curve_eq_phi2 t c r hr).trans (conditional_integral_eq t c r)

/-- Reflecting the wage coordinate partitions the selected cell into its
below-threshold and above-threshold masses. -/
theorem curve_reflect_outcome (m c r : ℝ) (hr : |r|<1) :
    curve (-m) c (-r) = Phi c - curve m c r := by
  rw [curve_eq_phi2 _ _ _ (by simpa using hr), curve_eq_phi2 _ _ _ hr,
    conditional_integral_eq, conditional_integral_eq]
  change _ = (∫ v in Iic c, pdf v) - _
  have hpdf : IntegrableOn pdf (Iic c) (volume : Measure ℝ) := (integrable_gaussianPDFReal 0 1).integrableOn
  rw [← integral_sub hpdf (integrand_integrable m r).integrableOn]
  apply integral_congr_ae
  filter_upwards with v
  have hidx : idx (-m) v (-r) = -idx m v r := by
    simp only [idx,scale,neg_sq]; ring
  rw [hidx,phi_neg]
  ring

end DRSelection.Gaussian.Plackett
