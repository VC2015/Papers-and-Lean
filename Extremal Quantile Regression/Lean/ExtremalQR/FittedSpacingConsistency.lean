import ExtremalQR.FittedSpacingShape
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
variable {mode : IntermediateSamplingMode} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
private abbrev V (d : ℕ) := Fin d → ℝ

/-- The two fitted quantiles entering an observed regression spacing. -/
structure FittedSpacing (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode) {d : ℕ}
    (row : X → V d) (β : ℝ → V d) (m : ℝ) (hm : 1 < m) where
  mq : ∀ n, Measurable (fun x => q x (S.p n*m))
  low : QuantileFit S row β
  high : QuantileFit (S.atLevel m (zero_lt_one.trans hm) mq) row β

variable {d : ℕ} {row : X → V d} {β : ℝ → V d} {m : ℝ} {hm : 1 < m}
variable {S : IntermediateSample P.toMeasure μ κ Q q K ξ mode}
noncomputable def FittedSpacing.eval (A : FittedSpacing S row β m hm) (n : ℕ) (w : Ω) (x : V d) : ℝ :=
  designFunctional x (A.high.coef n w-A.low.coef n w)
noncomputable def FittedSpacing.population (_A : FittedSpacing S row β m hm) (n : ℕ) (x : X) : ℝ :=
  designFunctional (row x) (β (S.p n*m)-β (S.p n))
noncomputable def referenceGap (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode) (m : ℝ) (n : ℕ) :=
  Q (m*S.p n)-Q (S.p n)

variable (A : FittedSpacing S row β m hm)
variable (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem FittedSpacing.population_shape :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |A.population n x/S.referenceGap m n-(K x)^ξ| < ε := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  have high n x : q x (S.p n*m) = designFunctional (row x) (β (S.p n*m)) := A.high.model n x
  simpa only [FittedSpacing.population,referenceGap,map_sub,high,A.low.model,mul_comm m (S.p _)] using
    S.densities.spacing_shape hlo hK S.small hm

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem FittedSpacing.population_limit (x : X) :
    Tendsto (fun n => A.population n x/S.referenceGap m n) atTop (𝓝 ((K x)^ξ)) := by
  exact Metric.tendsto_nhds.mpr fun ε he => (A.population_shape ε he).mono fun _ h => h x

include meas mK bound rank in
theorem FittedSpacing.uniform_shape (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => P.toMeasure {w | ∃ x, ε ≤ |A.eval n w (row x)/S.referenceGap m n-(K x)^ξ|}) atTop (𝓝 0) := by
  obtain ⟨E,cv,bd⟩ := S.fitted_spacing_error row meas mK B bound rank hm A.mq A.low A.high
  have high n x : q x (S.p n*m) = designFunctional (row x) (β (S.p n*m)) := A.high.model n x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (cv (ε/2) (half_pos he)) (.of_forall fun _ => zero_le _) _
  filter_upwards [bd,A.population_shape (ε/2) (half_pos he)] with n hn hn'
  apply measure_mono
  rintro w ⟨x,hx⟩
  have b : |A.eval n w (row x)/S.referenceGap m n-A.population n x/S.referenceGap m n| ≤ E n w := by
    simpa only [FittedSpacing.eval,FittedSpacing.population,referenceGap,map_sub,high,A.low.model] using hn w x
  have tri := abs_sub_le (A.eval n w (row x)/S.referenceGap m n) (A.population n x/S.referenceGap m n) ((K x)^ξ)
  change ε/2 ≤ dist (E n w) 0
  rw [Real.dist_eq,sub_zero]
  linarith [hn' x,le_abs_self (E n w)]

include meas mK bound rank in
theorem FittedSpacing.relative (x : X) :
    Converges P.toMeasure (fun n w => A.eval n w (row x)/A.population n x) 1 := by
  have pop := A.population_limit x
  have hat : Converges P.toMeasure (fun n w => A.eval n w (row x)/S.referenceGap m n) ((K x)^ξ) := by
    intro ε he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (A.uniform_shape meas mK B bound rank ε he) (fun _ => zero_le _) _
    exact fun n => measure_mono fun w h => ⟨x,h⟩
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  have kp := Real.rpow_pos_of_pos (hlo.trans_le (hK x).1) ξ
  have det : Converges P.toMeasure (fun n _ => A.population n x/S.referenceGap m n) ((K x)^ξ) := by
    intro ε he
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Metric.tendsto_nhds.mp pop ε he] with n hn
    simp [not_le.mpr hn]
  have h := map_const (pair_const hat det) (g := fun z : ℝ × ℝ => z.1/z.2) (continuous_fst.continuousAt.div continuous_snd.continuousAt kp.ne')
  dsimp only at h
  rw [div_self kp.ne'] at h
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [S.densities.gap_positive S.small hm] with n hn
  exact .of_forall fun w => div_div_div_cancel_right₀ (show S.referenceGap m n ≠ 0 from hn.ne') _ _
end ExtremalQR.Curvature.IntermediateSample
