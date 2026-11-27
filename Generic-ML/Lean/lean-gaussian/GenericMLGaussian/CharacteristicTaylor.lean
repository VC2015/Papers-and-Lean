import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Characteristic-function expansion under a uniform fractional moment. -/
open MeasureTheory ProbabilityTheory Filter Complex Asymptotics
open scoped Topology RealInnerProductSpace
namespace GenericMLGaussian
noncomputable section

private def quadCF (x : ℝ) : ℂ := 1+(x:ℂ)*I-(x:ℂ)^2/2

/-- For a fractional moment above two, a single global Taylor remainder
bound handles both the central and tail portions of each projected summand. -/
theorem expIRemainder {η : ℝ} (hη : 0<η) (hη' : η≤1) (x : ℝ) :
    ‖Complex.exp ((x:ℂ)*I)-quadCF x‖ ≤ (4+Real.exp 1)*|x|^(2+η) := by
  have hn : ‖(x:ℂ)*I‖ = |x| := by simp [Real.norm_eq_abs]
  by_cases hx : |x| ≤ 1
  · have approx := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x:ℂ)*I) 3
    have eq : (∑ m ∈ Finset.range 3, ((x:ℂ)*I)^m / m.factorial) = quadCF x := by
      simp [Finset.sum_range_succ, quadCF, Nat.factorial, mul_pow]
      ring
    rw [eq,hn] at approx
    have pow : |x|^3 ≤ |x|^(2+η) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx (by linarith) (by norm_num; linarith)
    exact approx.trans ((mul_le_mul pow (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le
      (Real.rpow_nonneg (abs_nonneg _) _)).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)))
  · have one : 1 ≤ |x| := (le_of_not_ge hx)
    have poly := norm_sub_le (1+(x:ℂ)*I) ((x:ℂ)^2/2)
    have linear := norm_add_le (1:ℂ) ((x:ℂ)*I)
    have total := norm_sub_le (Complex.exp ((x:ℂ)*I)) (quadCF x)
    change ‖quadCF x‖ ≤ _ at poly
    simp only [hn, norm_one, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat] at poly linear
    rw [Complex.norm_exp_ofReal_mul_I] at total
    have power : |x|^2 ≤ |x|^(2+η) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one (by norm_num; linarith)
    have bx : |x| ≤ |x|^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg x)]
    nlinarith [Real.exp_pos 1, mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg (abs_nonneg x) (2+η))]

/-- The polynomial used in the characteristic function has expectation
1−a² EX²/2 for a centered real X. -/
private theorem mean_quad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m2 : MemLp X 2 P) (mean : ∫ ω,X ω ∂P = 0) (a : ℝ) :
    (∫ ω, quadCF (a*X ω) ∂P) = 1 - (a:ℂ)^2 * ((∫ ω,X ω ^ 2 ∂P : ℝ):ℂ)/2 := by
  have ix : Integrable (fun ω => (X ω : ℂ)) P := (m2.integrable one_le_two).ofReal
  have ix2 : Integrable (fun ω => ((X ω ^ 2 : ℝ):ℂ)) P := m2.integrable_sq.ofReal
  have poly (ω : Ω) : quadCF (a*X ω) = (1+(a:ℂ)*I*(X ω :ℂ)) -
      ((a:ℂ)^2/2)*((X ω ^ 2 : ℝ):ℂ) := by unfold quadCF; push_cast; ring
  have ih : Integrable (fun ω => (1:ℂ)+(a:ℂ)*I*(X ω :ℂ)) P :=
    (integrable_const _).add (ix.const_mul _)
  simp only [poly, integral_sub ih (ix2.const_mul _),
    integral_add (integrable_const (1:ℂ)) (ix.const_mul _), integral_const_mul,
    integral_complex_ofReal, mean, ofReal_zero, mul_zero, add_zero, integral_const,
    probReal_univ, one_smul]
  ring

theorem integratedTaylor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (m2 : MemLp X 2 P) (mean : ∫ ω,X ω ∂P=0) {η : ℝ} (hη : 0<η)
    (hη' : η≤1) (moment : Integrable (fun ω => |X ω|^(2+η)) P) (a : ℝ) :
    ‖(∫ ω, Complex.exp ((a*X ω:ℝ)*I) ∂P) -
      (1 - (a:ℂ)^2 * ((∫ ω,X ω ^ 2 ∂P : ℝ):ℂ)/2)‖ ≤
      (4+Real.exp 1)*|a|^(2+η)*(∫ ω, |X ω|^(2+η) ∂P) := by
  let g := fun ω => Complex.exp ((a*X ω:ℝ)*I)
  let q := fun ω => quadCF (a*X ω)
  have ig : Integrable g P := by
    have xmeas := m2.aestronglyMeasurable.aemeasurable
    apply (integrable_const (μ := P) (1:ℝ)).mono' (by dsimp [g]; fun_prop)
    exact Filter.Eventually.of_forall (fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have iq : Integrable q P := by
    have ix := (m2.const_mul a).integrable one_le_two
    have isq := (m2.const_mul a).integrable_sq
    have linear := ix.ofReal.mul_const I
    have quadratic := isq.ofReal.div_const (2:ℂ)
    unfold q quadCF
    convert ((integrable_const (1:ℂ)).add linear).sub quadratic using 1
    funext ω
    change _ = 1 + ↑(a*X ω)*I - ↑((a*X ω)^2 : ℝ)/2
    rw [ofReal_pow]
  rw [← mean_quad P X m2 mean a, ← integral_sub ig iq, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (ig.sub iq).norm (moment.const_mul _)
  intro ω
  change ‖Complex.exp (((a*X ω:ℝ):ℂ)*I) - quadCF (a*X ω)‖ ≤
    (4+Real.exp 1)*|a|^(2+η)*|X ω|^(2+η)
  have ih := expIRemainder hη hη' (a*X ω)
  simpa only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc] using ih

/-- Uniform Lyapunov control gives the Gaussian limit of the nth power of one
row's characteristic function. Row distributions need not approach a law. -/
theorem triangularCharLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ℝ)
    (m2 : ∀ n, MemLp (X n) 2 (P n)) (mean : ∀ n, (∫ ω,X n ω ∂P n)=0)
    {v : ℝ} (second : ∀ n, (∫ ω,X n ω^2 ∂P n)=v)
    {η B : ℝ} (hη : 0<η) (hη' : η≤1)
    (moment : ∀ n, Integrable (fun ω => |X n ω|^(2+η)) (P n))
    (bound : ∀ n, (∫ ω, |X n ω|^(2+η) ∂P n) ≤ B) :
    Tendsto (fun (n : ℕ) => (∫ ω, Complex.exp (((Real.sqrt n)⁻¹ * X n ω : ℝ) * I) ∂P n)^n)
      atTop (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  let ψ := fun n : ℕ => ∫ ω, Complex.exp (((Real.sqrt n)⁻¹ * X n ω : ℝ)*I) ∂P n
  let t : ℂ := -(v:ℂ)/2
  have error_bound (n : ℕ) (hn : n ≠ 0) :
      ‖(n:ℂ)*(ψ n-1)-t‖ ≤ ((4+Real.exp 1)*B) * ((Real.sqrt n)⁻¹)^η := by
    have nc : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have sq : Real.sqrt n ^ 2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hp : 0 < Real.sqrt n := Real.sqrt_pos.2 (by positivity)
    have hc : ((Real.sqrt n : ℝ):ℂ)^2 = n := by exact_mod_cast sq
    have hc' : ((Real.sqrt n : ℝ):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have res := integratedTaylor (P n) (X n) (m2 n) (mean n) hη hη' (moment n) ((Real.sqrt n)⁻¹)
    rw [second n, abs_of_nonneg (inv_nonneg.mpr hp.le)] at res
    change ‖ψ n - _‖ ≤ _ at res
    have id : (n:ℂ)*(ψ n-1)-t = (n:ℂ)*(ψ n -
        (1-(((Real.sqrt n)⁻¹:ℝ):ℂ)^2*(v:ℂ)/2)) := by
      have scale : (n:ℂ)*(((Real.sqrt n:ℝ):ℂ)⁻¹)^2 = 1 := by
        rw [inv_pow, ← div_eq_mul_inv, hc, div_self (by exact_mod_cast hn)]
      dsimp [t]
      push_cast
      linear_combination (norm := ring_nf) -(v:ℂ)/2 * scale
    rw [id,norm_mul,Complex.norm_natCast]
    have b := mul_le_mul_of_nonneg_left (res.trans
      (mul_le_mul_of_nonneg_left (bound n) (by positivity))) (Nat.cast_nonneg n : (0:ℝ)≤n)
    refine b.trans_eq ?_
    rw [Real.rpow_add (inv_pos.mpr hp)]
    rw [Real.rpow_two]
    have scale : (n:ℝ)*(Real.sqrt n)⁻¹^2 = 1 := by
      rw [inv_pow, ← div_eq_mul_inv, sq, div_self nc]
    linear_combination (norm := ring_nf) ((4+Real.exp 1)*B*((Real.sqrt n)⁻¹)^η) * scale
  have decay : Tendsto (fun n : ℕ => ((Real.sqrt n)⁻¹)^η) atTop (𝓝 0) := by
    have ht := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def, Real.zero_rpow hη.ne'] using (Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto.comp ht
  have tend : Tendsto (fun n : ℕ => (n:ℂ)*(ψ n-1)-t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_ne_atTop 0).mono (fun n hn => error_bound n hn))
      (by simpa using decay.const_mul ((4+Real.exp 1)*B))
  have h := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => ψ n-1) (tendsto_sub_nhds_zero_iff.1 tend)
  simpa only [add_comm (1:ℂ), sub_add_cancel, ψ, t] using h

end
end GenericMLGaussian
