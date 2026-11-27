import GaussianCutoffs
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian.Plackett

/-- Integrating the joint density over either score gives the standard normal density. -/
theorem density_marginal (m r : ℝ) (hr : |r| < 1) :
    (∫ v, jointPdf m v r) = pdf m := by
  simp_rw [jointPdf_swap m _ r hr, jointPdf, idx]
  rw [integral_div,integral_const_mul]
  have shift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun v : ℝ => pdf (v / scale r)) (-r*m)
  have conv : (∫ v : ℝ, pdf ((v-r*m)/scale r)) = scale r := by
    rw [show (fun v : ℝ => pdf ((v-r*m)/scale r)) =
      (fun v : ℝ => pdf ((v + (-r*m))/scale r)) by ext; congr 2; ring, shift,
      Measure.integral_comp_div, abs_of_pos (scale_pos hr), smul_eq_mul]
    rw [show (∫ x, pdf x) = 1 from integral_gaussianPDFReal_eq_one 0 one_ne_zero,mul_one]
  rw [conv,mul_div_cancel_right₀ _ (scale_pos hr).ne']

private theorem jointPdf_nonneg (m v r : ℝ) : 0 ≤ jointPdf m v r :=
  div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
    (Real.sqrt_nonneg _)

private theorem measurable_jointPdf (m : ℝ) : Measurable (fun p : ℝ × ℝ => jointPdf m p.1 p.2) := by
  have hpdf : Measurable pdf := (continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_pdf x).continuousAt).measurable
  unfold jointPdf idx scale
  fun_prop (disch := assumption)

private theorem interior_restrict (a b : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    ∀ᵐ r ∂volume.restrict (Ioc a b), |r| < 1 := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo a b) measurableSet_Ioo] with r hr
  exact abs_lt.mpr ⟨ha.1.trans_lt hr.1, hr.2.trans_le hb.2⟩

theorem jointPdf_integrable_slab (m a b : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => jointPdf m p.1 p.2)
      (volume.prod (volume.restrict (Ioc a b))) := by
  apply (integrable_prod_iff' (measurable_jointPdf m).aestronglyMeasurable).2
  constructor
  · filter_upwards [interior_restrict a b ha hb] with r hr
    apply Integrable.of_integral_ne_zero
    rw [density_marginal m r hr]
    exact (gaussianPDFReal_pos 0 1 m one_ne_zero).ne'
  · apply ((integrableOn_const (C := pdf m)).2 (Or.inr (measure_Ioc_lt_top (μ := volume)))).congr
    filter_upwards [interior_restrict a b ha hb] with r hr
    simp only [Real.norm_eq_abs, abs_of_nonneg (jointPdf_nonneg _ _ _),density_marginal m r hr]

private theorem int_slab (m a b : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (hab : a ≤ b) : (∫ v, ∫ r in a..b, jointPdf m v r) = (b-a)*pdf m := by
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [integral_integral_swap (jointPdf_integrable_slab m a b ha hb)]
  have ht : (fun r : ℝ => ∫ v, jointPdf m v r) =ᵐ[volume.restrict (Ioc a b)] fun _ => pdf m :=
    (interior_restrict a b ha hb).mono fun r hr => density_marginal m r hr
  rw [integral_congr_ae ht,setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]

/-- The selection-score average for a constant local correlation reduces to that correlation.
The signed integral also covers either singular endpoint. -/
theorem average_jointPdf (m a b : ℝ) (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    (∫ v, ∫ r in a..b, jointPdf m v r) = (b-a)*pdf m := by
  rcases le_total a b with hab|hba
  · exact int_slab m a b ha hb hab
  · simp_rw [intervalIntegral.integral_symm b a]
    rw [integral_neg,int_slab m b a hb ha hba]
    ring

end DRSelection.Gaussian.Plackett
