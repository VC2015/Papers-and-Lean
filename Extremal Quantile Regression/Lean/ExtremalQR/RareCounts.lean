import ExtremalQR.Nonregression
import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# Binomial counts at extreme thresholds

At a moving threshold let `p n` be the chance that one observation falls below it. If
`n * p n` tends to `Λ`, then the probability of exactly `j` observations below the
threshold tends to the mass at `j` of the Poisson law of mean `Λ`. The threshold may
vary with the sample size. This flexibility allows the same limit to cover each tail type.
-/

open Filter Asymptotics
open scoped Topology BigOperators

namespace ExtremalQR.RareCounts

/-- An asymptotically finite expected number of rare events makes each marginal probability
vanish. -/
theorem rare_probability_tendsto_zero {p : ℕ → ℝ} {Λ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 Λ)) :
    Tendsto p atTop (𝓝 0) := by
  have hzero := h.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at hzero
  apply hzero.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [Function.comp_apply, mul_comm, mul_left_comm, hn']

/-- The binomial probability of no event tends to the Poisson void probability. -/
theorem rare_void_limit {p : ℕ → ℝ} {Λ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 Λ)) :
    Tendsto (fun n => (1 - p n)^n) atTop (𝓝 (Real.exp (-Λ))) := by
  let D (n : ℕ) (t : ℝ) := max (1 + t / n) 0 ^ n
  have hd (n : ℕ) : Monotone (D n) := by
    intro a b hab
    dsimp [D]
    gcongr
  have hf (t : ℝ) : Tendsto (fun n => D n t) atTop (𝓝 (Real.exp t)) := by
    apply (tendsto_one_plus_div_pow_exp t).congr'
    have hdiv := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop t
    have hpos : ∀ᶠ n : ℕ in atTop, -1 < t / (n : ℝ) := hdiv.eventually_const_lt (by norm_num)
    filter_upwards [hpos] with n hn
    simp [D, max_eq_left (show 0 ≤ 1 + t / n by linarith)]
  have hg := Nonregression.tendsto_moving_threshold hd hf Real.continuous_exp.continuousAt h.neg
  have hp := (rare_probability_tendsto_zero h).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  apply hg.congr'
  filter_upwards [eventually_ge_atTop 1, hp] with n hn hpn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have heq : -((n : ℝ) * p n) / n = -p n := by field_simp; ring
  dsimp [D]
  rw [heq, ← sub_eq_add_neg, max_eq_left (sub_nonneg.mpr hpn.le)]

/-- Each fixed count has an explicit limit, including the case of zero limiting intensity. -/
theorem binomial_mass_limit {p : ℕ → ℝ} {Λ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 Λ)) (j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) * p n ^ j * (1 - p n) ^ (n - j))
      atTop (𝓝 (Λ ^ j / j.factorial * Real.exp (-Λ))) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^j / j.factorial * (p n)^j)
      atTop (𝓝 (Λ^j / j.factorial)) := by
    convert (h.pow j).div_const (j.factorial : ℝ) using 1
    funext n
    simp [mul_pow, div_eq_mul_inv, mul_right_comm]
  have hchoose : Tendsto (fun n : ℕ => (n.choose j : ℝ) * p n ^ j)
      atTop (𝓝 (Λ^j / j.factorial)) :=
    ((isEquivalent_choose j).mul (IsEquivalent.refl (u := fun n : ℕ => p n ^ j))).tendsto_nhds_iff.mpr hpow
  have hbase : Tendsto (fun n => 1 - p n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (rare_probability_tendsto_zero h)
  have hfill : Tendsto (fun n => (1 - p n)^n / (1 - p n)^j)
      atTop (𝓝 (Real.exp (-Λ))) := by
    simpa using (rare_void_limit h).div (hbase.pow j) (by simp)
  apply (hchoose.mul hfill).congr'
  filter_upwards [eventually_ge_atTop j, hbase.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn hpos
  rw [pow_sub₀ (1 - p n) hpos.ne' hn, div_eq_mul_inv]

/-- The probability of at most `r` events tends to the corresponding sum of Poisson masses.
Its complement, as a function of the intensity, is the distribution function of the
`(r+1)`st arrival. -/
theorem binomial_lower_tail_limit {p : ℕ → ℝ} {Λ : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 Λ)) (r : ℕ) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (r+1),
      (n.choose j : ℝ) * p n^j * (1-p n)^(n-j))
      atTop (𝓝 (∑ j ∈ Finset.range (r+1), Λ^j / j.factorial * Real.exp (-Λ))) :=
  tendsto_finset_sum _ (fun j _ => binomial_mass_limit h j)

end ExtremalQR.RareCounts
