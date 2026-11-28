import ExtremalQR.FittedSpacingConsistency
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
variable {mode : IntermediateSamplingMode} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
private abbrev V (d : ℕ) := Fin d → ℝ
variable {d : ℕ} {row : X → V d} {β : ℝ → V d} {m : ℝ} {hm : 1 < m}
variable {S : IntermediateSample P.toMeasure μ κ Q q K ξ mode}
variable (A : FittedSpacing S row β m hm)
variable (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
private theorem ratio_units (a b s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) : (a/s)/(b/t)*(s/t) = a/b := by
  by_cases h : b = 0
  · simp [h]
  · field_simp; ring

include meas mK bound rank

/-- Equation (6.1) at different levels and designs, including both the
deterministic limit and consistency of the estimated ratio in 6.1(ii). -/
theorem FittedSpacing.cross_ratio {l : ℝ} (hl : 0 < l) (mq : ∀ n, Measurable (fun x => q x (S.p n*l)))
    (L : FittedSpacing (S.atLevel l hl mq) row β m hm) (x y : X) :
    let R := fun n => L.population n x/A.population n y
    let r := l^(-ξ)*((K x)^ξ/(K y)^ξ)
    Tendsto R atTop (𝓝 r) ∧ Converges P.toMeasure
      (fun n w => L.eval n w (row x)/A.eval n w (row y)-R n) 0 := by
  intro R r
  let T := S.atLevel l hl mq
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  have kp x := Real.rpow_pos_of_pos (hlo.trans_le (hK x).1) ξ
  have den := A.population_limit y
  have num := L.population_limit x
  have gap := shifted_reference_spacing S.densities S.small hm hl
  have ha := A.relative meas mK B bound rank y
  have hb := L.relative meas mK B bound rank x
  have gp := S.densities.gap_positive S.small hm
  have tp := T.densities.gap_positive T.small hm
  have lim : Tendsto R atTop (𝓝 r) := by
    apply (gap.mul (num.div den (kp y).ne')).congr'
    filter_upwards [gp,tp] with n gn tn
    change (T.referenceGap m n/S.referenceGap m n)*((L.population n x/T.referenceGap m n)/(A.population n y/S.referenceGap m n)) = _
    change 0 < S.referenceGap m n at gn
    change 0 < T.referenceGap m n at tn
    rw [mul_comm]; exact ratio_units _ _ _ _ tn.ne' gn.ne'
  have nz : ∀ᶠ n in atTop, L.population n x ≠ 0 ∧ A.population n y ≠ 0 := by
    filter_upwards [num.eventually_ne (kp x).ne',den.eventually_ne (kp y).ne'] with n hx hy
    exact ⟨fun h => hx (by simp [h]),fun h => hy (by simp [h])⟩
  exact ⟨lim,(ratio_consistency nz hb ha lim).2⟩

theorem FittedSpacing.at_mean (spacing : ∀ᶠ n in atTop, S.referenceGap m n =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*m)-β (S.p n))) :
    Converges P.toMeasure (fun n w => A.eval n w (S.meanRow row n w)/S.referenceGap m n) 1 := by
  have cv := (S.iid_feasible_regression row meas mK B bound rank hm A.mq β A.low.model A.high.model
    A.low.coef A.high.coef A.low.measurable A.high.measurable A.low.minimizes A.high.minimizes spacing).2.1
  apply cv.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [spacing] with n hn
  exact .of_forall fun w => by rw [hn]; rfl

/-- The log ratio in 6.1(iii) evaluated at the observed sample mean. -/
theorem FittedSpacing.pickands_at_mean {l : ℝ} (hl : 0 < l) (ne : l ≠ 1)
    (mq : ∀ n, Measurable (fun x => q x (S.p n*l))) (L : FittedSpacing (S.atLevel l hl mq) row β m hm)
    (base : ∀ᶠ n in atTop, S.referenceGap m n =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*m)-β (S.p n)))
    (shift : ∀ᶠ n in atTop, (S.atLevel l hl mq).referenceGap m n =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β ((S.p n*l)*m)-β (S.p n*l))) :
    Converges P.toMeasure (fun n w => -Real.log (L.eval n w (S.meanRow row n w)/A.eval n w (S.meanRow row n w))/Real.log l) ξ := by
  let T := S.atLevel l hl mq
  have lo := A.at_mean meas mK B bound rank base
  have hi := L.at_mean meas mK B bound rank shift
  have gap := shifted_reference_spacing S.densities S.small hm hl
  have det : Converges P.toMeasure (fun n _ => T.referenceGap m n/S.referenceGap m n) (l^(-ξ)) := by
    intro ε he
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Metric.tendsto_nhds.mp gap ε he] with n hn
    change dist (T.referenceGap m n/S.referenceGap m n) _ < ε at hn
    simp [not_le.mpr hn]
  have ratio := map_const (pair_const (pair_const hi lo) det)
    (g := fun z : (ℝ×ℝ)×ℝ => z.1.1/z.1.2*z.2) (by fun_prop (disch := norm_num))
  apply pickands_consistency l ξ hl ne
  dsimp only at ratio
  rw [div_one,one_mul] at ratio
  apply ratio.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [S.densities.gap_positive S.small hm,T.densities.gap_positive T.small hm] with n hb ht
  apply ae_of_all; intro w
  change (_/T.referenceGap m n)/(_/S.referenceGap m n)*(T.referenceGap m n/S.referenceGap m n) = _
  change 0 < S.referenceGap m n at hb
  change 0 < T.referenceGap m n at ht
  exact ratio_units _ _ _ _ ht.ne' hb.ne'

/-- The uniform design ratio of 6.1(iv), with the estimated spacing at the
sample mean in the denominator. Theorem 3.1 identifies the profile K^ξ
with x'c in the power cases. -/
theorem FittedSpacing.uniform_at_mean (spacing : ∀ᶠ n in atTop, S.referenceGap m n =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*m)-β (S.p n))) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => P.toMeasure {w | ∃ x, ε ≤ |A.eval n w (row x)/A.eval n w (S.meanRow row n w)-(K x)^ξ|})
      atTop (𝓝 0) := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  let shape := fun v : ℝ => v^ξ
  have cont : ContinuousOn shape (Icc lo hi) := fun x hx =>
    (Real.continuousAt_rpow_const x ξ (Or.inl (hlo.trans_le hx.1).ne')).continuousWithinAt
  obtain ⟨C,bC⟩ := (isCompact_Icc.image_of_continuousOn cont).bddAbove
  have b x : |(K x)^ξ| ≤ |C| := by
    rw [abs_of_nonneg (Real.rpow_nonneg (hlo.trans_le (hK x).1).le _)]
    exact (bC (mem_image_of_mem shape (hK x))).trans (le_abs_self C)
  let δ := min (1/2:ℝ) (ε/(4*(1+|C|)))
  have hd : 0 < δ := lt_min (by norm_num) (div_pos he (by positivity))
  have small : δ ≤ 1/2 := min_le_left _ _
  have prod : δ*(1+|C|) ≤ ε/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(1+|C|))).mp (min_le_right (1/2:ℝ) (ε/(4*(1+|C|))))
    dsimp [δ]; linarith
  let U := fun n => {w | ∃ x, δ ≤ |A.eval n w (row x)/S.referenceGap m n-(K x)^ξ|}
  let V := fun n => {w | δ ≤ dist (A.eval n w (S.meanRow row n w)/S.referenceGap m n) 1}
  have lim := (A.uniform_shape meas mK B bound rank δ hd).add ((A.at_mean meas mK B bound rank spacing) δ hd)
  rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (.of_forall fun _ => zero_le _) _
  filter_upwards [S.densities.gap_positive S.small hm] with n pn
  apply (measure_mono (t := U n ∪ V n) ?_).trans (measure_union_le _ _)
  rintro w ⟨x,hx⟩
  by_contra h
  have h₁ : |A.eval n w (row x)/S.referenceGap m n-(K x)^ξ| < δ :=
    lt_of_not_ge fun h' => h (Or.inl ⟨x,h'⟩)
  let a := A.eval n w (row x)/S.referenceGap m n
  let v := A.eval n w (S.meanRow row n w)/S.referenceGap m n
  have h₂ : |v-1| < δ := lt_of_not_ge fun h' => h (Or.inr (by simpa only [V,v,mem_setOf_eq,Real.dist_eq] using h'))
  have vpos : 1/2 < v := by linarith [(abs_lt.mp h₂).1]
  have e : |a-(K x)^ξ*v| ≤ δ*(1+|C|) := by
    calc
      _ = |(a-(K x)^ξ)-(K x)^ξ*(v-1)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ δ+|C| * δ := by rw [abs_mul]; exact add_le_add h₁.le (mul_le_mul (b x) h₂.le (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  have id : a/v-(K x)^ξ = (a-(K x)^ξ*v)/v := by field_simp [(show 0 < v by linarith).ne']; ring
  have eq : a/v = A.eval n w (row x)/A.eval n w (S.meanRow row n w) :=
    div_div_div_cancel_right₀ (show S.referenceGap m n ≠ 0 from pn.ne') _ _
  rw [← eq,id,abs_div,abs_of_pos (show 0 < v by linarith)] at hx
  have hh := (le_div_iff₀ (show 0 < v by linarith)).mp hx
  nlinarith [mul_lt_mul_of_pos_left vpos he]

end ExtremalQR.Curvature.IntermediateSample
