import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The bounded, centered scalar characteristic function at central-limit scaling. -/

open MeasureTheory ProbabilityTheory Complex Filter Finset
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.CLT

theorem taylor3 (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖exp z - (1 + z + z^2/2)‖ ≤ ‖z‖^3 := by
  have h := Complex.exp_bound hz (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [norm_nonneg z, pow_nonneg (norm_nonneg z) 3]

/-- Uniform cubic estimate for a centered law carried by [-B,B]. -/
theorem charFun_quadratic_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (B h : ℝ)
    (_hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |x| ≤ B) (hm : ∫ x, x ∂μ = 0)
    (hh : 0 ≤ h) (hsmall : h*B ≤ 1) :
    ‖charFun μ h - (1 - (h:ℂ)^2 * (↑(∫ x, x^2 ∂μ) : ℂ)/2)‖ ≤ (h*B)^3 := by
  let z (x : ℝ) : ℂ := (h:ℂ) * x * I
  let q (x : ℝ) : ℂ := 1 + ((h:ℂ) * I) * x + (-(h:ℂ)^2/2) * (↑(x^2 : ℝ) : ℂ)
  have iz : Integrable (fun x => exp (z x)) μ :=
    (integrable_const (1:ℝ)).mono' ((Complex.continuous_exp.comp
      (show Continuous z by dsimp [z]; fun_prop)).aestronglyMeasurable) (ae_of_all _ (fun x => by
      simp [z, ← Complex.ofReal_mul]))
  have ix : Integrable (fun x : ℝ => x) μ :=
    (integrable_const B).mono' aestronglyMeasurable_id hb
  have ix2 : Integrable (fun x : ℝ => x^2) μ := by
    apply (integrable_const (B^2)).mono' (by fun_prop)
    filter_upwards [hb] with x hx
    simp only [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have ia := ix.ofReal.const_mul ((h:ℂ) * I)
  have ib := ix2.ofReal.const_mul (-(h:ℂ)^2/2)
  have iq : Integrable q μ := ((integrable_const (1:ℂ)).add ia).add ib
  have qmean : (∫ x, q x ∂μ) = 1 - (h:ℂ)^2 * (↑(∫ x, x^2 ∂μ) : ℂ)/2 := by
    unfold q
    rw [integral_add (f := fun x : ℝ => (1:ℂ) + ((h:ℂ)*I)*x)
      (g := fun x : ℝ => (-(h:ℂ)^2/2) * (↑(x^2 : ℝ) : ℂ)) ((integrable_const _).add ia) ib,
      integral_add (f := fun _ : ℝ => (1:ℂ)) (g := fun x : ℝ => ((h:ℂ)*I)*x) (integrable_const _) ia]
    simp only [integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul, integral_complex_ofReal, hm]
    have hmean : (∫ x : ℝ, (x : ℂ) ∂μ) = 0 := by
      rw [integral_complex_ofReal (f := fun x : ℝ => x), hm, Complex.ofReal_zero]
    rw [hmean]
    ring
  have err (x : ℝ) (hx : |x| ≤ B) : ‖exp (z x) - q x‖ ≤ (h*B)^3 := by
    have hn : ‖z x‖ ≤ h*B := by
      simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left hx hh
    have hq : q x = 1 + z x + (z x)^2 / 2 := by
      simp only [q, z, Complex.ofReal_pow, mul_pow, Complex.I_sq]
      ring
    rw [hq]
    exact (taylor3 _ (hn.trans hsmall)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _)
  rw [charFun_apply_real, ← qmean, ← integral_sub iz iq]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (hb.mono err)

theorem power_difference (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := norm_add_le ((a^n-b^n)*a) (b^n*(a-b))
    have hid : a^(n+1)-b^(n+1) = (a^n-b^n)*a + b^n*(a-b) := by ring
    rw [hid]
    rw [norm_mul, norm_mul, norm_pow] at h
    have h₁ := mul_le_mul_of_nonneg_left ha (norm_nonneg (a^n-b^n))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) (norm_nonneg b) hb) (norm_nonneg (a-b))
    push_cast
    nlinarith

/-- The characteristic function of a bounded centered mark at frequency 1/√n,
raised to the nth power, converges to the centered Gaussian characteristic function
with the mark's actual second moment. A frequency or vector projection may be
absorbed into the mark before applying the theorem. -/
theorem tendsto_charFun_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂μ, |x| ≤ B) (hm : (∫ x, x ∂μ) = 0) :
    Tendsto (fun n : ℕ => charFun μ (Real.sqrt (n:ℝ))⁻¹ ^ n) atTop
      (𝓝 (Complex.exp (-(↑(∫ x, x^2 ∂μ) : ℂ)/2))) := by
  let v : ℝ := (∫ x, x^2 ∂μ)/2
  let h (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hh (n) : 0 ≤ h n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
      simpa [Real.sqrt_eq_rpow] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact tendsto_inv_atTop_zero.comp hs
  have hB0 : Tendsto (fun n => h n * B) atTop (𝓝 0) := by simpa using hh0.mul_const B
  have hv0 : Tendsto (fun n => (h n)^2 * v) atTop (𝓝 0) := by simpa using (hh0.pow 2).mul_const v
  have hbound : Tendsto (fun n => h n * B^3 + (h n)^2 * v^2) atTop (𝓝 0) := by
    simpa using (hh0.mul_const (B^3)).add ((hh0.pow 2).mul_const (v^2))
  have hgoal : Tendsto (fun n : ℕ => charFun μ (h n) ^ n) atTop (𝓝 (Complex.exp (-(v:ℂ)))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hbound
    filter_upwards [eventually_ge_atTop 1, hB0.eventually_le_const (by norm_num : (0:ℝ) < 1),
      hv0.eventually_le_const (by norm_num : (0:ℝ) < 1)] with n hn hsmall hsmallv
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnorm : (n:ℝ) * (h n)^2 = 1 := by
      dsimp [h]
      rw [inv_pow, Real.sq_sqrt hn0.le, mul_inv_cancel₀ hn0.ne']
    let z : ℂ := -(↑((h n)^2 * v) : ℂ)
    have hnormz : ‖z‖ = (h n)^2 * v := by
      rw [show z = -(↑((h n)^2*v):ℂ) from rfl, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hv)]
    have hexp : exp z ^ n = exp (-(v:ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      dsimp [z]; push_cast
      have hcast : (n:ℂ) * (h n:ℂ)^2 = 1 := by exact_mod_cast hnorm
      linear_combination -(v:ℂ) * hcast
    have hsg : ‖exp z‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      change -((h n)^2*v) ≤ 0
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hv)
    have e₁ : ‖charFun μ (h n) - (1+z)‖ ≤ (h n * B)^3 := by
      convert charFun_quadratic_error μ B (h n) hB hb hm (hh n) hsmall using 3
      dsimp [z,v]; push_cast; ring
    have e₂ : ‖(1+z) - exp z‖ ≤ ((h n)^2*v)^2 := by
      rw [norm_sub_rev, ← hnormz, ← sub_sub]
      exact Complex.norm_exp_sub_one_sub_id_le (hnormz.trans_le hsmallv)
    have htri := dist_triangle (charFun μ (h n)) (1+z) (exp z)
    simp only [dist_eq_norm] at htri
    have err := htri.trans (add_le_add e₁ e₂)
    rw [← hexp, dist_eq_norm]
    calc ‖charFun μ (h n)^n - exp z^n‖
        ≤ (n:ℝ) * ‖charFun μ (h n) - exp z‖ :=
          power_difference _ _ (norm_charFun_le_one _) hsg n
      _ ≤ (n:ℝ) * ((h n * B)^3 + ((h n)^2*v)^2) := mul_le_mul_of_nonneg_left err hn0.le
      _ = h n * B^3 + (h n)^2 * v^2 := by
        linear_combination (h n * B^3 + (h n)^2 * v^2) * hnorm
  convert hgoal using 3
  dsimp [v]; push_cast; ring

end DRSelection.CLT
