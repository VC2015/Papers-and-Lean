import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic

open Filter Complex
open scoped Topology

namespace ExtremalQR.IntermediateScore

/-- The characteristic function of one centered Bernoulli score at frequency u. -/
noncomputable def factor (p u : ℝ) : ℂ :=
  (1 - p : ℝ) * Complex.exp (((-p*u : ℝ) : ℂ) * I) +
  (p:ℂ) * Complex.exp ((((1-p)*u : ℝ) : ℂ) * I)

/-- The Gaussian factor with the variance p(1-p) of one observation. -/
noncomputable def gaussianFactor (p u : ℝ) : ℂ :=
  Complex.exp (((-(p*(1-p)*u^2/2) : ℝ) : ℂ))

noncomputable def poly (x : ℝ) : ℂ := 1 + (x:ℂ)*I - x^2/2

theorem exp_taylor {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x:ℂ)*I) - poly x‖ ≤ |x|^3 := by
  have hn : ‖(x:ℂ)*I‖ = |x| := by simp
  have he := Complex.exp_bound (x := (x:ℂ)*I) (hn ▸ hx) (n := 3) (by decide)
  have hs : ∑ i ∈ Finset.range 3, ((x:ℂ)*I)^i / i.factorial = poly x := by
    norm_num [Finset.sum_range_succ, Nat.factorial, poly, mul_pow, I_sq]
    ring
  rw [hs, hn] at he
  norm_num [Nat.factorial] at he
  linarith [pow_nonneg (abs_nonneg x) 3]

private theorem factor_norm_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (u : ℝ) :
    ‖factor p u‖ ≤ 1 := by
  unfold factor
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp'), mul_one]
  linarith

private theorem gaussian_norm_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (u : ℝ) :
    ‖gaussianFactor p u‖ ≤ 1 := by
  rw [gaussianFactor, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  have := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (sq_nonneg u)
  linarith

/-- Replacing one bounded centered score by a Gaussian with matching variance
has an error of order p |u|³. The factor p is essential for intermediate
quantiles. -/
theorem factor_error {p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : |u| ≤ 1) :
    ‖factor p u - gaussianFactor p u‖ ≤ 3 * p * |u|^3 := by
  let q := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp'
  have hq' : q ≤ 1 := by dsimp [q]; linarith
  let a := -p*u
  let b := q*u
  have ha : |a| = p * |u| := by simp [a, abs_mul, abs_of_nonneg hp]
  have hb : |b| = q * |u| := by simp [b, abs_mul, abs_of_nonneg hq]
  have ha' : |a| ≤ 1 := by rw [ha]; exact mul_le_one₀ hp' (abs_nonneg _) hu
  have hb' : |b| ≤ 1 := by rw [hb]; exact mul_le_one₀ hq' (abs_nonneg _) hu
  let d : ℝ := - (p*q*u^2/2)
  let Q : ℂ := 1 + (d:ℂ)
  have hmix : (q:ℂ) * poly a + (p:ℂ) * poly b = Q := by
    dsimp [poly, Q, d, a, b, q]
    push_cast
    ring
  have hΔ : ‖factor p u - Q‖ ≤ 2*p*|u|^3 := by
    have hid : factor p u - Q =
        (q:ℂ)*(Complex.exp ((a:ℂ)*I)-poly a) + (p:ℂ)*(Complex.exp ((b:ℂ)*I)-poly b) := by
      rw [← hmix]
      dsimp [factor, a, b, q]
      push_cast
      ring
    rw [hid]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq, abs_of_nonneg hp]
    have eA := mul_le_mul_of_nonneg_left (exp_taylor ha') hq
    have eB := mul_le_mul_of_nonneg_left (exp_taylor hb') hp
    rw [ha, mul_pow] at eA
    rw [hb, mul_pow] at eB
    have hp3 : p^3 ≤ p := pow_le_of_le_one hp hp' (by decide)
    have hq3 : q^3 ≤ 1 := pow_le_one₀ hq hq'
    have hbottom : q * (p^3*|u|^3) ≤ p * |u|^3 := by
      calc _ ≤ 1 * (p*|u|^3) := by gcongr
           _ = _ := one_mul _
    have htop : p*(q^3*|u|^3) ≤ p*|u|^3 := by
      calc _ ≤ p*(1*|u|^3) := by gcongr
           _ = _ := by ring
    linarith
  have hdpos : 0 ≤ p*q*u^2/2 := by positivity
  have hdabs : |d| = p*q*|u|^2/2 := by simp [d, abs_of_nonneg hdpos, sq_abs]
  have hdsmall : |d| ≤ p * |u| := by
    rw [hdabs]
    have hu2 : |u|^2 ≤ |u| := pow_le_of_le_one (abs_nonneg u) hu (by decide)
    have hbound : p*q*|u|^2 ≤ p*1*|u| := by gcongr
    nlinarith [mul_nonneg hp (abs_nonneg u)]
  have hd1 : ‖(d:ℂ)‖ ≤ 1 := by
    simpa using hdsmall.trans (mul_le_one₀ hp' (abs_nonneg _) hu)
  have hD : ‖gaussianFactor p u - Q‖ ≤ p*|u|^3 := by
    have he := Complex.norm_exp_sub_one_sub_id_le hd1
    change ‖Complex.exp (d:ℂ) - (1+(d:ℂ))‖ ≤ _
    rw [← sub_sub]
    apply he.trans
    simp only [Complex.norm_real, Real.norm_eq_abs, pow_two]
    calc
      |d| * |d| ≤ (p*|u|)*(p*q*|u|^2/2) := by rw [←hdabs]; gcongr
      _ ≤ (1*|u|)*(p*1*|u|^2) := by
        apply mul_le_mul
        · gcongr
        · have hbound : p*q*|u|^2 ≤ p*1*|u|^2 := by gcongr
          nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg |u|)]
        · positivity
        · positivity
      _ = _ := by ring
  calc
    _ = ‖(factor p u - Q) - (gaussianFactor p u-Q)‖ := by congr 1; ring
    _ ≤ ‖factor p u-Q‖ + ‖gaussianFactor p u-Q‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

theorem power_contraction {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n*‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a^(n+1)-b^(n+1) = a^n*(a-b) + (a^n-b^n)*b := by ring
    rw [h]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, norm_pow, Nat.cast_succ]
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg a) ha (n:=n)) (norm_nonneg (a-b))
    have h₂ := mul_le_mul_of_nonneg_left hb (norm_nonneg (a^n-b^n))
    linarith

/-- For intermediate orders, the characteristic function of the standardized
binomial score converges pointwise to exp(-t²/2). -/
theorem bernoulli_score_transform_tendsto (T : ℕ → ℕ) (p : ℕ → ℝ)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hp' : ∀ n, p n ≤ 1)
    (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => factor (p n) (t / Real.sqrt (p n * (T n:ℝ))) ^ T n)
      atTop (𝓝 (Complex.exp (((-t^2/2 : ℝ) : ℂ)))) := by
  let s n := Real.sqrt (p n * (T n:ℝ))
  let u n := t / s n
  have hsq n : s n ^ 2 = p n * T n := Real.sq_sqrt (mul_nonneg (hp n).le (Nat.cast_nonneg _))
  have hs n : 0 < s n := Real.sqrt_pos.mpr (mul_pos (hp n) (Nat.cast_pos.mpr (hT n)))
  have hsi : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := by
    simpa [s, Function.comp_def, Real.sqrt_inv] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hcount)
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u, div_eq_mul_inv] using hsi.const_mul t
  have hu' : ∀ᶠ n in atTop, |u n| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hu 1 one_pos] with n hn
    simpa [Real.dist_eq] using hn.le
  have herror : Tendsto (fun n => factor (p n) (u n)^T n - gaussianFactor (p n) (u n)^T n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => 3 * |t|^3 * (s n)⁻¹)
    · filter_upwards [hu'] with n hn
      have H := power_contraction (factor_norm_le (hp n).le (hp' n) (u n))
        (gaussian_norm_le (hp n).le (hp' n) (u n)) (T n)
      apply H.trans
      apply (mul_le_mul_of_nonneg_left (factor_error (hp n).le (hp' n) hn) (Nat.cast_nonneg _)).trans
      apply le_of_eq
      calc
        (T n:ℝ) * (3 * p n * |u n|^3) = 3 * |t|^3 * (p n * T n) / (s n)^3 := by
          simp [u, abs_div, abs_of_pos (hs n), div_pow]; ring
        _ = _ := by rw [← hsq]; field_simp [(hs n).ne']; ring
    · simpa using hsi.const_mul (3*|t|^3)
  have hG : Tendsto (fun n => gaussianFactor (p n) (u n)^T n) atTop
      (𝓝 (Complex.exp (((-t^2/2 : ℝ) : ℂ)))) := by
    have hlim : Tendsto (fun n => -(1-p n)*t^2/2) atTop (𝓝 (-t^2/2)) := by
      simpa using (((tendsto_const_nhds (x:=1)).sub hsmall).neg.mul_const (t^2)).div_const 2
    have he : Tendsto (fun n => Complex.exp (((-(1-p n)*t^2/2 : ℝ):ℂ))) atTop
        (𝓝 (Complex.exp (((-t^2/2 : ℝ):ℂ)))) := Complex.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)
    apply he.congr'
    apply Eventually.of_forall
    intro n
    change Complex.exp _ = gaussianFactor (p n) (u n)^T n
    rw [gaussianFactor, ← Complex.exp_nat_mul]
    congr 1
    norm_cast
    change -(1-p n)*t^2/2 = (T n:ℝ) * (-(p n * (1-p n) * (t/s n)^2/2))
    field_simp [(hs n).ne']
    rw [hsq]
    ring
  have H := herror.add hG
  change Tendsto (fun n => factor (p n) (u n)^T n) _ _
  simpa only [sub_add_cancel, zero_add] using H

/-- The limit on the right is the characteristic function of the standard
normal probability measure in mathlib. -/
theorem bernoulli_score_transform_gaussian (T : ℕ → ℕ) (p : ℕ → ℝ)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hp' : ∀ n, p n ≤ 1)
    (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n * (T n:ℝ)) atTop atTop) (t : ℝ) :
    Tendsto (fun n => factor (p n) (t / Real.sqrt (p n * (T n:ℝ))) ^ T n)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t)) := by
  rw [ProbabilityTheory.charFun_gaussianReal]
  simpa [neg_div] using bernoulli_score_transform_tendsto T p hT hp hp' hsmall hcount t

end ExtremalQR.IntermediateScore
