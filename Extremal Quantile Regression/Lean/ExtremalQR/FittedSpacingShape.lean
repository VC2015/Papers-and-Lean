import ExtremalQR.FeasibleJoint
import ExtremalQR.ConditionalGaps
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
variable {mode : IntermediateSamplingMode} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
private abbrev V (d : ℕ) := Fin d → ℝ

/-- A measurable selection of the sample regression quantile at the levels
of S, and the corresponding population coefficient. -/
structure QuantileFit (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode) {d : ℕ}
    (row : X → V d) (β : ℝ → V d) where
  coef : ℕ → Ω → V d
  measurable : ∀ n, Measurable (coef n)
  model : ∀ n x, q x (S.p n) = designFunctional (row x) (β (S.p n))
  minimizes : ∀ n w t, ∑ j, Extreme.checkLoss (S.p n)
      ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (coef n w)) ≤
    ∑ j, Extreme.checkLoss (S.p n) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t)

variable (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
variable {d : ℕ} (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)

include meas mK bound rank

theorem fit_error_relative {β : ℝ → V d} (f : QuantileFit S row β) {m : ℝ} (hm : 1 < m)
    (gap : ℕ → ℝ) (rate : Tendsto (fun n => (S.scale m n*gap n)⁻¹) atTop (𝓝 0)) :
    Converges P.toMeasure (fun n w => ‖f.coef n w-β (S.p n)‖/gap n) 0 := by
  obtain ⟨H,hs,hc,hM⟩ := S.exists_design_hessian row meas mK B bound rank
  obtain ⟨G,_,mz,_,hz⟩ := S.iid_regression_weak row meas B bound (fun n => β (S.p n)) f.model
    f.coef f.measurable f.minimizes hm H hs hc (fun t => by simpa only [designFunctional_apply] using hM t)
  let z := fun n w => S.scale m n • (f.coef n w-β (S.p n))
  have tight : BoundedInProb P.toMeasure (fun n w => ‖z n w‖) := by
    simpa only [BoundedInProb,abs_of_nonneg (norm_nonneg _)] using ExtremalQR.StochasticArgmin.tight_of_weak P z mz _ hz
  apply (small_mul_tight rate tight).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [S.scale_eventually_pos hm] with n hn
  exact .of_forall fun w => by
    simp only [z,norm_smul,Real.norm_eq_abs,abs_of_pos hn,mul_inv_rev,div_eq_inv_mul]
    simp only [mul_assoc,inv_mul_cancel_left₀ hn.ne']

/-- Uniform approximation of the fitted spacing by the population spacing on
the reference scale. A single vanishing random bound applies to all designs. -/
theorem fitted_spacing_error {β : ℝ → V d} {m : ℝ} (hm : 1 < m)
    (mq : ∀ n, Measurable (fun x => q x (S.p n*m)))
    (f : QuantileFit S row β) (g : QuantileFit (S.atLevel m (zero_lt_one.trans hm) mq) row β) :
    let D := fun n => Q (m*S.p n)-Q (S.p n)
    let gap := fun n x => q x (S.p n*m)-q x (S.p n)
    let hat := fun n w x => designFunctional (row x) (g.coef n w-f.coef n w)
    ∃ E : ℕ → Ω → ℝ, Converges P.toMeasure E 0 ∧
      ∀ᶠ n in atTop, ∀ w x, |hat n w x/D n-gap n x/D n| ≤ E n w := by
  intro D gap hat
  let T := S.atLevel m (zero_lt_one.trans hm) mq
  have pos := S.densities.gap_positive S.small hm
  have low : Tendsto (fun n => (S.scale m n*D n)⁻¹) atTop (𝓝 0) := by
    apply S.rootCount_tendsto.inv_tendsto_atTop.congr'
    filter_upwards [pos] with n hn
    simp only [D,scale,div_mul_cancel₀ _ hn.ne']; rfl
  have high : Tendsto (fun n => (T.scale m n*D n)⁻¹) atTop (𝓝 0) := by
    have h := (shifted_reference_spacing S.densities S.small hm (zero_lt_one.trans hm)).mul T.rootCount_tendsto.inv_tendsto_atTop
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [pos,T.densities.gap_positive T.small hm,T.rootCount_tendsto.eventually_gt_atTop 0] with n hd hg hr
    change ((Q (m*T.p n)-Q (T.p n))/D n)*(T.rootCount n)⁻¹ = ((T.rootCount n/(Q (m*T.p n)-Q (T.p n)))*D n)⁻¹
    change 0 < D n at hd
    field_simp [hd.ne',hg.ne',hr.ne']; ring
  let H := ∑ i, (B i:ℝ)
  let e := fun n w => g.coef n w-β (T.p n)
  let e' := fun n w => f.coef n w-β (S.p n)
  let E := fun n w => H*(‖e n w‖/D n+‖e' n w‖/D n)
  have ll := S.fit_error_relative row meas mK B bound rank f hm D low
  have hh := T.fit_error_relative row meas mK B bound rank g hm D high
  have cv := map_const (pair_const hh ll) (g := fun p : ℝ × ℝ => H*(p.1+p.2)) (by fun_prop)
  refine ⟨E,by simpa only [zero_add,mul_zero] using cv,?_⟩
  filter_upwards [pos] with n hn w x
  have id : hat n w x-gap n x = designFunctional (row x) (e n w-e' n w) := by
    change designFunctional (row x) (_-_) - (q x (T.p n)-q x (S.p n)) = _
    rw [g.model,f.model]
    simp only [e,e',map_sub]; ring
  have b := (abs_design_le B _ _ (fun i => bound i x)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le (e n w) (e' n w)) (Finset.sum_nonneg fun i _ => (B i).coe_nonneg))
  change 0 < D n at hn
  rw [← sub_div,id,abs_div,abs_of_pos hn]
  exact (div_le_div_of_nonneg_right b hn.le).trans_eq (by dsimp [E,H]; ring)
end ExtremalQR.Curvature.IntermediateSample
