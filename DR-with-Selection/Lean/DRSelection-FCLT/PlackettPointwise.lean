import GaussianCurve
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian.Plackett

def pdf (x : ℝ) := gaussianPDFReal 0 1 x
def scale (r : ℝ) := Real.sqrt (1-r^2)
def idx (m v r : ℝ) := (m-r*v)/scale r
def jointPdf (m v r : ℝ) := pdf v * pdf (idx m v r) / scale r
def dIntegrand (m v r : ℝ) := pdf v * pdf (idx m v r) * ((r*m-v)/(scale r)^3)

theorem conditional_integral_eq (m c r : ℝ) :
    Phi2 m c r = ∫ v in Iic c, pdf v * Phi (idx m v r) := by
  unfold Phi2
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ Iic c
  · simp only [indicator_of_mem hv, smul_eq_mul, pdf, idx, scale]
    congr 2
    ring
  · simp [indicator_of_not_mem hv]

theorem scale_pos {r : ℝ} (hr : |r| < 1) : 0 < scale r := by
  apply Real.sqrt_pos.2
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < 1+r by linarith)]

theorem scale_sq {r : ℝ} (hr : |r| < 1) : scale r ^ 2 = 1-r^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (scale_pos hr)).le

theorem hasDerivAt_pdf (x : ℝ) : HasDerivAt pdf (-x*pdf x) x := by
  have expr : pdf = fun t : ℝ => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-t^2/2) := by
    ext; simp [pdf, gaussianPDFReal]
  rw [expr]
  have h := (((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul
      (Real.sqrt (2*Real.pi))⁻¹)
  convert h using 1
  simp; ring

theorem hasDerivAt_tail {f : ℝ → ℝ} (hcont : Continuous f) (hint : Integrable f)
    (t : ℝ) : HasDerivAt (fun x => ∫ v in Iic x, f v) (f t) t := by
  have repr : (fun x => ∫ v in Iic x, f v) = fun x =>
      (∫ v in Iic (0:ℝ), f v) + ∫ v in (0:ℝ)..x, f v := by
    ext x
    linarith [intervalIntegral.integral_Iic_sub_Iic (a:=0) (b:=x) hint.integrableOn hint.integrableOn]
  rw [repr]
  exact (intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable)
       hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add _

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt Phi (pdf x) x := by
  apply hasDerivAt_tail (f:=pdf)
  · exact continuous_iff_continuousAt.mpr fun z => (hasDerivAt_pdf z).continuousAt
  · exact integrable_gaussianPDFReal 0 1

theorem hasDerivAt_scale {r : ℝ} (hr : |r| < 1) : HasDerivAt scale (-r / scale r) r := by
  have h := (((hasDerivAt_id r).pow 2).const_sub 1).sqrt (Real.sqrt_pos.mp (scale_pos hr)).ne'
  convert h using 1
  simp [scale]; ring

theorem corr_density_deriv (m v r : ℝ) (hr : |r|<1) :
    HasDerivAt (fun t => pdf v * Phi (idx m v t)) (dIntegrand m v r) r := by
  have si := (scale_pos hr).ne'
  have hnum := (((hasDerivAt_id r).mul_const v).const_sub m)
  have h := hnum.div (hasDerivAt_scale hr) si
  have hi : HasDerivAt (idx m v) ((r*m-v)/(scale r)^3) r := by
    convert h using 1
    simp only [id_eq, one_mul]
    field_simp [si]
    linear_combination (v * scale r^3) * scale_sq hr
  exact ((hasDerivAt_phi _).comp r hi).const_mul (pdf v) |>.congr_deriv (by dsimp [dIntegrand]; ring)

theorem coordinate_density_deriv (m v r : ℝ) (hr : |r|<1) :
    HasDerivAt (fun t => jointPdf m t r) (dIntegrand m v r) v := by
  have si := (scale_pos hr).ne'
  have hi : HasDerivAt (fun t => idx m t r) (-r/scale r) v := by
    simpa [idx] using ((((hasDerivAt_id v).const_mul r).const_sub m).div_const (scale r))
  have h := ((hasDerivAt_pdf v).mul ((hasDerivAt_pdf _).comp v hi)).div_const (scale r)
  convert h using 1
  dsimp [jointPdf, dIntegrand, idx, Function.comp_def]
  field_simp [si]
  linear_combination (pdf v * v * scale r^3 * pdf ((m-r*v)/scale r)) * scale_sq hr

end DRSelection.Gaussian.Plackett
