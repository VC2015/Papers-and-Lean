import GaussianBridge
import Mathlib.Probability.Distributions.Gaussian

open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace DRSelection.Gaussian

private abbrev γ := gaussianReal 0 1

/-- A unit linear combination of two independent standard normals is standard normal. -/
theorem unitGaussianProjection (a b : ℝ) (hab : a^2 + b^2 = 1) :
    (γ.prod γ).map (fun p : ℝ × ℝ => a*p.1 + b*p.2) = γ := by
  let X := fun p : ℝ × ℝ => a*p.1 + b*p.2
  have hX : Measurable X := (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((γ.prod γ).map X) t =
        ∫ p, Complex.exp ((↑t : ℂ) * ↑(X p) * Complex.I) ∂γ.prod γ := by
      rw [charFun_apply_real, integral_map hX.aemeasurable]
      exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    _ = ∫ p : ℝ × ℝ, Complex.exp ((↑(t*a) : ℂ) * ↑p.1 * Complex.I) *
          Complex.exp ((↑(t*b) : ℂ) * ↑p.2 * Complex.I) ∂γ.prod γ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [← Complex.exp_add]
      congr 1
      dsimp [X]
      push_cast
      ring
    _ = charFun γ (t*a) * charFun γ (t*b) := by
      simpa only [charFun_apply_real] using integral_prod_mul (μ := γ) (ν := γ)
        (fun x : ℝ => Complex.exp ((↑(t*a) : ℂ)*↑x*Complex.I))
        (fun x : ℝ => Complex.exp ((↑(t*b) : ℂ)*↑x*Complex.I))
    _ = charFun γ t := by
      dsimp [γ]
      rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      have hc : (a : ℂ)^2 + (b : ℂ)^2 = 1 := by exact_mod_cast hab
      push_cast
      linear_combination -(t:ℂ)^2 / 2 * hc

/-- Integrating the conditional normal probability over the selection index recovers
the unconditional outcome margin. -/
theorem gaussianProbitMarginal (m r : ℝ) (hr : |r| < 1) :
    (∫ v, Phi (m/Real.sqrt (1-r^2) + (-r/Real.sqrt (1-r^2))*v) ∂γ) = Phi m := by
  let b := Real.sqrt (1-r^2)
  have hb : 0 < b := by
    apply Real.sqrt_pos.mpr
    obtain ⟨hl,hu⟩ := abs_lt.mp hr
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+r by linarith)]
  have hb2 : b^2 = 1-r^2 := Real.sq_sqrt (by nlinarith [Real.sqrt_pos.mp hb])
  let X := fun p : ℝ × ℝ => r*p.1 + b*p.2
  let f := fun v : ℝ => m/b + (-r/b)*v
  have hX : Measurable X := (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hm : (γ.prod γ).map X = γ := unitGaussianProjection r b (by linarith)
  have hE : MeasurableSet (X ⁻¹' Iic m) := hX measurableSet_Iic
  have hsec (v : ℝ) : Prod.mk v ⁻¹' (X ⁻¹' Iic m) = Iic (f v) := by
    ext u
    change r*v+b*u ≤ m ↔ u ≤ m/b + (-r/b)*v
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hb]
    constructor <;> intro h <;> linarith [mul_comm b u]
  have hmarg : γ (Iic m) = ∫⁻ v, γ (Prod.mk v ⁻¹' (X ⁻¹' Iic m)) ∂γ := by
    calc
      γ (Iic m) = (γ.prod γ).map X (Iic m) := congrArg (fun μ : Measure ℝ => μ (Iic m)) hm.symm
      _ = _ := by rw [Measure.map_apply hX measurableSet_Iic, Measure.prod_apply hE]
  rw [phi_eq_gaussian_probability m]
  change _ = (γ (Iic m)).toReal
  rw [hmarg]
  simp_rw [hsec]
  change (∫ v, Phi (f v) ∂γ) = _
  have hi : Integrable (fun v => Phi (f v)) γ := by
    apply (integrable_const (μ := γ) (1 : ℝ)).mono'
    · exact (phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phi_mem_unit _).1]
        exact (phi_mem_unit _).2
  have hp (v : ℝ) : γ (Iic (f v)) = ENNReal.ofReal (Phi (f v)) := by
    rw [phi_eq_gaussian_probability, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hp]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun v => (phi_mem_unit (f v)).1),
    ENNReal.toReal_ofReal (integral_nonneg fun v => (phi_mem_unit (f v)).1)]

end DRSelection.Gaussian
