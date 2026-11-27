import TwoCut
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Identification in the conditional-normal integral coordinates of equation (2.9). -/
open MeasureTheory Set ProbabilityTheory
noncomputable section

namespace DRSelection.Gaussian

/-- The standard normal cumulative distribution, written as the integral of its density. -/
def Phi (t : ℝ) : ℝ := ∫ x in Iic t, gaussianPDFReal 0 1 x

private theorem pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]
  fun_prop

private theorem pdf_pos (x : ℝ) : 0 < gaussianPDFReal 0 1 x :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

theorem phi_continuous : Continuous Phi := by
  have repr : Phi = fun t => Phi 0 + ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := by
    ext t
    have h := intervalIntegral.integral_Iic_sub_Iic
      (a := 0) (b := t) (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn
    change Phi t - Phi 0 = _ at h
    linarith
  rw [repr]
  exact continuous_const.add ((integrable_gaussianPDFReal 0 1).continuous_primitive 0)

theorem phi_strictMono : StrictMono Phi := by
  intro x y hxy
  apply sub_pos.mp
  unfold Phi
  rw [intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn]
  exact intervalIntegral.integral_pos hxy pdf_cont.continuousOn
    (fun t _ => (pdf_pos t).le) ⟨x, ⟨le_rfl,hxy.le⟩,pdf_pos x⟩

theorem phi_mem_unit (t : ℝ) : Phi t ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg fun z => (pdf_pos z).le
  · unfold Phi
    rw [← integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero]
    exact setIntegral_le_integral (integrable_gaussianPDFReal 0 1)
      (Filter.Eventually.of_forall fun z => (pdf_pos z).le)

private theorem integrable_affine (a b : ℝ) :
    Integrable (fun x => Phi (a+b*x)) (gaussianReal 0 1) := by
  apply (integrable_const (μ := gaussianReal 0 1) (1:ℝ)).mono'
  · exact (phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (phi_mem_unit _).1]
      exact (phi_mem_unit _).2

private theorem scale_pos {r : ℝ} (hr : |r| < 1) : 0 < Real.sqrt (1-r^2) := by
  apply Real.sqrt_pos.2
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
  nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < 1+r by linarith)]

/-- The slope and intercept determine both parameters on the interior correlation domain. -/
theorem recover {m r M R : ℝ} (hr : |r| < 1) (hR : |R| < 1)
    (ha : m / Real.sqrt (1-r^2) = M / Real.sqrt (1-R^2))
    (hb : -r / Real.sqrt (1-r^2) = -R / Real.sqrt (1-R^2)) :
    m = M ∧ r = R := by
  have sp := scale_pos hr
  have Sp := scale_pos hR
  have cross := (div_eq_div_iff sp.ne' Sp.ne').mp hb
  have square := congrArg (fun z : ℝ => z ^ 2) cross
  simp only [mul_pow, neg_sq, Real.sq_sqrt (Real.sqrt_pos.mp sp).le,
    Real.sq_sqrt (Real.sqrt_pos.mp Sp).le] at square
  have hsq : r^2 = R^2 := by nlinarith only [square]
  rw [hsq] at ha hb
  exact ⟨(div_left_inj' Sp.ne').mp ha, neg_inj.mp ((div_left_inj' Sp.ne').mp hb)⟩

/-- The lower-orthant Gaussian probability in its usual conditional-normal integral form. -/
def Phi2 (m c r : ℝ) : ℝ :=
  ∫ v in Iic c, Phi (m / Real.sqrt (1 - r^2) + (-r / Real.sqrt (1-r^2))*v)
    ∂(gaussianReal 0 1)
theorem phi_eq_gaussian_probability (t : ℝ) :
    Phi t = (gaussianReal 0 1).real (Iic t) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact (ENNReal.toReal_ofReal (phi_mem_unit t).1).symm

/-- The two probabilities in equation (2.9) determine the finite outcome
score and interior correlation at any pair of ordered, finite cutoffs. -/
theorem identify {m r M R c d : ℝ} (hr : |r| < 1) (hR : |R| < 1) (cuts : c < d)
    (h₁ : Phi2 m c r = Phi2 M c R) (h₂ : Phi2 m d r = Phi2 M d R) :
    m = M ∧ r = R := by
  have ac := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero
  letI : NoAtoms (gaussianReal 0 1) :=
    ⟨fun x => gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (measure_singleton x)⟩
  have massL : 0 < gaussianReal 0 1 (Iio c) := by
    apply pos_iff_ne_zero.mpr
    intro h
    simpa [Real.volume_Iio] using ac h
  have massR : 0 < gaussianReal 0 1 (Ioc c d) := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hz := ac h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
    exact (not_le_of_gt (sub_pos.mpr cuts)) hz
  obtain ⟨ha,hb⟩ := DRSelection.TwoCut.identify phi_strictMono cuts massL massR
    (integrable_affine _ _) (integrable_affine _ _) h₁ h₂
  exact recover hr hR ha hb

end DRSelection.Gaussian
