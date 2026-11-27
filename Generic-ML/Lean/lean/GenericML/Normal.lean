import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith

/-! Distribution function and quantiles of the standard normal law. -/
open MeasureTheory Set Filter
open scoped Topology
namespace GenericML.Normal
noncomputable section

/-- The distribution function of the mean-zero, variance-one Gaussian measure. -/
def cdf (x : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

private abbrev density (x : ℝ) := ProbabilityTheory.gaussianPDFReal 0 1 x

theorem cdf_eq_probability (x : ℝ) :
    cdf x = (ProbabilityTheory.gaussianReal 0 1).real (Iic x) :=
  ProbabilityTheory.cdf_eq_real _ _

theorem cdf_nonneg (x : ℝ) : 0 ≤ cdf x := ProbabilityTheory.cdf_nonneg _ _

theorem cdf_le_one (x : ℝ) : cdf x ≤ 1 := ProbabilityTheory.cdf_le_one _ _

private theorem density_integrable : Integrable density := ProbabilityTheory.integrable_gaussianPDFReal _ _
private theorem density_continuous : Continuous density := by
  unfold density ProbabilityTheory.gaussianPDFReal
  fun_prop

private theorem cdf_integral (x : ℝ) : cdf x = ∫ t in Iic x, density t := by
  rw [cdf_eq_probability, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal) ≠ 0)]
  exact ENNReal.toReal_ofReal (integral_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _))

private theorem density_even (x : ℝ) : density (-x) = density x := by
  simp [density, ProbabilityTheory.gaussianPDFReal]

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have total := intervalIntegral.integral_Iic_add_Ioi (b := x)
    density_integrable.integrableOn density_integrable.integrableOn
  rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num : (1:NNReal) ≠ 0)] at total
  have flip := integral_comp_neg_Ioi x density
  simp only [density_even] at flip
  rw [cdf_integral, cdf_integral, ← flip]
  linarith

theorem cdf_zero : cdf 0 = 1/2 := by
  have h := cdf_neg 0
  rw [neg_zero] at h
  linarith

private theorem hasDerivAt_cdf (x : ℝ) : HasDerivAt cdf (density x) x := by
  have shift (z : ℝ) : cdf z = (∫ t in (0:ℝ)..z, density t) + cdf 0 := by
    simp only [cdf_integral]
    linarith [intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=z)
      density_integrable.integrableOn density_integrable.integrableOn]
  have h := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=x) density_integrable.intervalIntegrable
    density_continuous.stronglyMeasurable.stronglyMeasurableAtFilter density_continuous.continuousAt
  exact (h.add_const (cdf 0)).congr_of_eventuallyEq (Eventually.of_forall shift)

theorem continuous_cdf : Continuous cdf := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_cdf x).continuousAt)

theorem strictMono_cdf : StrictMono cdf := strictMono_of_deriv_pos (fun x => by
  rw [(hasDerivAt_cdf x).deriv]
  exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (by norm_num))

theorem convexOn_cdf : ConvexOn ℝ (Iic 0) cdf := by
  apply MonotoneOn.convexOn_of_deriv (convex_Iic _) continuous_cdf.continuousOn
    (fun x _ => (hasDerivAt_cdf x).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(hasDerivAt_cdf x).deriv, (hasDerivAt_cdf y).deriv]
  have hy' : y ∈ Iic (0:ℝ) := interior_subset hy
  change y ≤ 0 at hy'
  simp only [density, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ -(x+y) by linarith)]

theorem cdf_lipschitz (x y : ℝ) : |cdf y-cdf x| ≤ (Real.sqrt (2*Real.pi))⁻¹ * |y-x| := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ) (𝕜:=ℝ)
    (fun z _ => (hasDerivAt_cdf z).differentiableAt) _ convex_univ (mem_univ x) (mem_univ y)
  intro z _
  rw [(hasDerivAt_cdf z).deriv, Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  simp only [density, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_of_le_one_right (by positivity)
  apply Real.exp_le_one_iff.mpr
  nlinarith [sq_nonneg z]

theorem cdf_add_le (z r : ℝ) (hr : 0 ≤ r) : cdf (z+r) ≤ cdf z + r / Real.sqrt (2*Real.pi) := by
  have b := cdf_lipschitz z (z+r)
  rw [add_sub_cancel_left, abs_of_nonneg hr] at b
  rw [div_eq_mul_inv]
  linarith [le_abs_self (cdf (z+r)-cdf z), mul_comm r (Real.sqrt (2*Real.pi))⁻¹]

theorem exists_cutoff {u : ℝ} (hu : 0 < u) (hu' : u < 1) : ∃ z, cdf z = u := by
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).eventually
    (gt_mem_nhds hu)).exists
  obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).eventually
    (lt_mem_nhds hu')).exists
  change cdf a < u at ha
  change u < cdf b at hb
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc ((strictMono_cdf.lt_iff_lt).mp (ha.trans hb)).le
    continuous_cdf.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨z,hz⟩

end
end GenericML.Normal
