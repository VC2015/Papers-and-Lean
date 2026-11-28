import ExtremalQR.BoundedScore
open Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.IntermediateScore
noncomputable section

private theorem quadratic_taylor (x : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I)-poly x‖ ≤ 4*x^2 := by
  by_cases hx : |x| ≤ 1
  · exact (exp_taylor hx).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg x),sq_abs x,
        show |x|^3 = x^2*|x| by rw [pow_succ,sq_abs],sq_nonneg x])
  · have bd := (norm_sub_le (Complex.exp ((x:ℂ)*Complex.I)) (poly x)).trans
        (add_le_add_left (norm_sub_le _ _) _)
    have h := norm_add_le (1:ℂ) ((x:ℂ)*Complex.I)
    simp only [poly,Complex.norm_exp_ofReal_mul_I,norm_div,norm_pow,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,norm_one,Complex.norm_ofNat,sq_abs] at bd h
    unfold poly
    nlinarith only [bd,h,le_of_not_ge hx,sq_abs x,sq_nonneg (|x|-1)]

/-- Lindeberg's small-tail estimate gives a Gaussian limit for the product
of the one-block characteristic functions. The block law and size may
both vary with the row. -/
theorem lindeberg_transform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (lp : ∀ n, MemLp (X n) 2 P) (mx : ∀ n, Measurable (X n))
    (center : ∀ᶠ n in atTop, ∫ w, X n w ∂P = 0) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (D : ℝ)
    (second : Tendsto (fun n => (k n:ℝ)*(∫ w, (X n w)^2 ∂P)) atTop (𝓝 D))
    (lind : ∀ ε > 0, Tendsto (fun n => (k n:ℝ)*(∫ w, if ε < |X n w| then (X n w)^2 else 0 ∂P)) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ w, Complex.exp ((X n w:ℂ)*Complex.I) ∂P)^(k n))
      atTop (𝓝 (Complex.exp (((-D/2:ℝ):ℂ)))) := by
  let v := fun n => ∫ w, (X n w)^2 ∂P
  let F := fun n => ∫ w, Complex.exp ((X n w:ℂ)*Complex.I) ∂P
  let G := fun n => Complex.exp (((-v n/2:ℝ):ℂ))
  have vp n : 0 ≤ v n := integral_nonneg fun _ => sq_nonneg _
  have vi : Tendsto v atTop (𝓝 0) := by
    have top : Tendsto (fun n => (k n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
    apply (second.div_atTop top).congr'
    filter_upwards [top.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ hn.ne'
  have fe n : ‖F n‖ ≤ 1 := (norm_integral_le_integral_norm _).trans_eq (by simp [Complex.norm_exp_ofReal_mul_I])
  have ge n : ‖G n‖ ≤ 1 := by simp only [G,Complex.norm_exp,Complex.ofReal_re,Real.exp_le_one_iff]; linarith [vp n]
  have taylor (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1) : ∀ᶠ n in atTop,
      ‖F n-(1+((-v n/2:ℝ):ℂ))‖ ≤ δ*v n+4*(∫ w, if δ < |X n w| then (X n w)^2 else 0 ∂P) := by
    filter_upwards [center] with n mean
    let f := X n
    let tail := fun w => if δ < |f w| then (f w)^2 else 0
    have it : Integrable tail P := (lp n).integrable_sq.indicator (measurableSet_lt measurable_const (mx n).abs)
    have ip : Integrable (fun w => poly (f w)) P := by
      have ih := (((lp n).integrable one_le_two).ofReal.mul_const Complex.I)
      have isq := (lp n).integrable_sq.ofReal.div_const (2:ℂ)
      simp only [poly,f,← Complex.ofReal_pow]
      exact ((integrable_const (1:ℂ)).add ih).sub isq
    have ie : Integrable (fun w => Complex.exp ((f w:ℂ)*Complex.I)) P :=
      (integrable_const (1:ℝ)).mono' (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (mx n)).mul_const _)).aestronglyMeasurable
        (.of_forall fun w => (Complex.norm_exp_ofReal_mul_I _).le)
    have ep : (∫ w, poly (f w) ∂P) = 1+((-v n/2:ℝ):ℂ) := by
      simp only [poly,f,← Complex.ofReal_pow]
      rw [integral_sub (f := fun w => 1+((X n w:ℝ):ℂ)*Complex.I) (g := fun w => (((X n w)^2:ℝ):ℂ)/2) ((integrable_const (1:ℂ)).add (((lp n).integrable one_le_two).ofReal.mul_const Complex.I))
        ((lp n).integrable_sq.ofReal.div_const 2),
        integral_add (f := fun _ : Ω => (1:ℂ)) (g := fun w => (X n w:ℂ)*Complex.I) (integrable_const (1:ℂ)) (((lp n).integrable one_le_two).ofReal.mul_const Complex.I),
        integral_mul_const,integral_div,integral_complex_ofReal,integral_complex_ofReal]
      simp [f,mean,v]; ring
    rw [← ep]
    change ‖(∫ w, Complex.exp ((f w:ℂ)*Complex.I) ∂P)-_‖ ≤ _
    rw [← integral_sub ie ip]
    apply (norm_integral_le_of_norm_le (((lp n).integrable_sq.const_mul δ).add (it.const_mul 4)) ?_).trans_eq
    · simp only [Pi.add_apply]
      rw [integral_add ((lp n).integrable_sq.const_mul δ) (it.const_mul 4),integral_const_mul,integral_const_mul]
    · apply ae_of_all; intro w
      change _ ≤ δ*(f w)^2+4*tail w
      by_cases high : δ < |f w|
      · exact (quadratic_taylor _).trans (by simp only [tail,if_pos high]; nlinarith [mul_nonneg hd.le (sq_nonneg (f w))])
      · have h := le_of_not_gt high
        apply (exp_taylor (h.trans hu)).trans
        simp only [tail,if_neg high,mul_zero,add_zero,pow_succ |f w| 2,sq_abs]
        nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (f w))]
  have small : Tendsto (fun n => (k n:ℝ)*‖F n-(1+((-v n/2:ℝ):ℂ))‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let δ := min 1 (ε/(4*(|D|+1)))
    have hd : 0 < δ := lt_min zero_lt_one (by positivity)
    have bound := second.eventually_lt_const (show D < |D|+1 by linarith [le_abs_self D])
    filter_upwards [bound,taylor δ hd (min_le_left _ _),(lind δ hd).eventually_lt_const (show 0 < ε/8 by positivity)] with n bd tay part
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
    have split := mul_le_mul_of_nonneg_left tay (Nat.cast_nonneg (k n) : (0:ℝ) ≤ _)
    have lim := (le_div_iff₀ (by positivity : 0 < 4*(|D|+1))).mp (min_le_right 1 (ε/(4*(|D|+1))))
    change δ*(4*(|D|+1)) ≤ ε at lim
    change (k n:ℝ)*v n < |D|+1 at bd
    nlinarith only [split,mul_lt_mul_of_pos_left bd hd,lim,part,he]
  have gauss : ∀ᶠ n in atTop, ‖G n-(1+((-v n/2:ℝ):ℂ))‖ ≤ (v n)^2 := by
    filter_upwards [vi.eventually_lt_const (show (0:ℝ)<2 by norm_num)] with n hn
    have absd : ‖((-v n/2:ℝ):ℂ)‖ = v n/2 := by simp [abs_of_nonneg (vp n)]
    rw [show G n-(1+((-v n/2:ℝ):ℂ)) = G n-1-((-v n/2:ℝ):ℂ) by ring]
    exact (Complex.norm_exp_sub_one_sub_id_le (absd ▸ (by linarith : v n/2 ≤ 1))).trans (by rw [absd]; nlinarith [sq_nonneg (v n)])
  have diff : Tendsto (fun n => F n^(k n)-G n^(k n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => (k n:ℝ)*‖F n-(1+((-v n/2:ℝ):ℂ))‖+((k n:ℝ)*v n)*v n) atTop (𝓝 0) by simpa using small.add (second.mul vi))
    filter_upwards [gauss] with n gn
    apply (power_contraction (fe n) (ge n) _).trans
    have triangle := norm_sub_le (F n-(1+((-v n/2:ℝ):ℂ))) (G n-(1+((-v n/2:ℝ):ℂ)))
    rw [sub_sub_sub_cancel_right] at triangle
    nlinarith only [mul_le_mul_of_nonneg_left (triangle.trans (add_le_add_left gn _)) (Nat.cast_nonneg (k n) : (0:ℝ) ≤ _)]
  have gl : Tendsto (fun n => G n^(k n)) atTop (𝓝 (Complex.exp (((-D/2:ℝ):ℂ)))) := by
    have hh := Complex.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (second.neg.div_const 2))
    apply hh.congr
    intro n
    dsimp [G]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simpa only [sub_add_cancel,zero_add] using diff.add gl
end
end ExtremalQR.IntermediateScore
