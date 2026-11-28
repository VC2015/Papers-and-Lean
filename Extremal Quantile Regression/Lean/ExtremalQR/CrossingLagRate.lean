import ExtremalQR.ScoreCovarianceSum
open Filter Set
open scoped Topology
namespace ExtremalQR.PointProcess

/-- The rate condition of Lemma 9.6(ii) in the form needed after summing
the interpolated mixing bound. -/
theorem crossing_rate {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < p n)
    {γ : ℝ} (hg : 0 < γ)
    (rate : Tendsto (fun n : ℕ => p n ^ (1-2/γ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (p n/Real.sqrt (p n*n))^γ / p n) atTop (𝓝 0) := by
  have lim := (Real.continuous_rpow_const (show 0 ≤ γ/2 by positivity)).continuousAt.tendsto.comp rate
  rw [Real.zero_rpow (show γ/2 ≠ 0 by positivity)] at lim
  apply lim.congr'
  filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n pn hn
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  change (p n ^ (1-2/γ)/(n:ℝ))^(γ/2) = _
  rw [Real.div_rpow (Real.rpow_nonneg pn.le _) nn.le,← Real.rpow_mul pn.le,
    Real.div_rpow pn.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul (mul_nonneg pn.le nn.le),
    Real.mul_rpow pn.le nn.le]
  have exp1 : (1-2/γ)*(γ/2) = γ/2-1 := by field_simp
  rw [exp1,Real.rpow_sub pn,Real.rpow_one,show 1/2*γ = γ/2 by ring]
  have exp2 : p n^γ = p n^(γ/2)*p n^(γ/2) := by rw [← Real.rpow_add pn]; congr 1; ring
  rw [exp2]
  field_simp [pn.ne',(Real.rpow_pos_of_pos pn (γ/2)).ne',(Real.rpow_pos_of_pos nn (γ/2)).ne']; ring

theorem crossing_lag_sum {p q : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < p n)
    (hq : ∀ᶠ n in atTop, 0 ≤ q n) (a : ℕ → ℕ → ℝ) (C M γ φ : ℝ)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hg : 0 < γ) (hg' : γ < 1)
    (decay : 1/(1-γ) < φ)
    (rate : Tendsto (fun n => q n^γ/p n) atTop (𝓝 0))
    (short : ∀ᶠ n in atTop, ∀ s, 0 < s → |a n s| ≤ C*q n)
    (long : ∀ᶠ n in atTop, ∀ s : ℕ, 0 < s → |a n s| ≤ M*(s:ℝ)^(-φ)) :
    Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n s|)/p n) atTop (𝓝 0) := by
  let f (s : ℕ) := (s:ℝ)^(-φ*(1-γ))
  have d := (div_lt_iff₀ (sub_pos.mpr hg')).mp decay
  have sum : Summable f := Real.summable_nat_rpow.mpr (by linarith : -φ*(1-γ) < -1)
  let H := C^γ * M^(1-γ) * ∑' s, f s
  apply squeeze_zero' (hp.mono fun n pn => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) pn.le) _
    (show Tendsto (fun n => H*(q n^γ/p n)) atTop (𝓝 0) by simpa using rate.const_mul H)
  filter_upwards [hp,hq,short,long] with n pn qn sh lg
  apply (div_le_iff₀ pn).mpr
  have bound s (hs : s ∈ Finset.Ico 1 n) :
      |a n s| ≤ (C^γ*M^(1-γ)*q n^γ)*f s := by
    have ss := (Finset.mem_Ico.mp hs).1
    have h := mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (sh s ss) hg.le)
      (Real.rpow_le_rpow (abs_nonneg _) (lg s ss) (sub_nonneg.mpr hg'.le))
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (mul_nonneg hc qn) _)
    by_cases z : a n s = 0
    · simp [z]; dsimp [f]; positivity
    rw [← Real.rpow_add (abs_pos.mpr z),show γ+(1-γ) = 1 by ring,Real.rpow_one,
      Real.mul_rpow hc qn,Real.mul_rpow hm (Real.rpow_nonneg (Nat.cast_nonneg s) _),
      ← Real.rpow_mul (Nat.cast_nonneg s)] at h
    exact h.trans_eq (by dsimp [f]; ring)
  apply (Finset.sum_le_sum bound).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum.sum_le_tsum _ fun s _ => Real.rpow_nonneg (Nat.cast_nonneg s) _)
    (by positivity : 0 ≤ C^γ*M^(1-γ)*q n^γ)).trans_eq
  dsimp [H,f]; field_simp; ring
end ExtremalQR.PointProcess
