import ExtremalQR.FeasibleInputs
import ExtremalQR.SpacingLaw

/-! The feasible scale in (5.9) uses two fitted regression quantiles and the
sample mean of the regressors. The observations at both levels are shared. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
private abbrev V (d : ℕ) := Fin d → ℝ

/-- The feasible-scale ratio for both sampling modes (5.9). Applied to the intermediate sequence
at any positive multiplier, this gives the same conclusion at that level. The
reference quantile is normalized at the population design mean as in (5.2).
The fitted denominator is nonzero with probability tending to one. -/
theorem iid_feasible_regression (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    {d : ℕ} (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    {m : ℝ} (hm : 1 < m) (mq : ∀ n, Measurable (fun x => q x (S.p n*m)))
    (β : ℝ → V d) (hβ : ∀ n x, q x (S.p n) = designFunctional (row x) (β (S.p n)))
    (hβ' : ∀ n x, q x (S.p n*m) = designFunctional (row x) (β (S.p n*m)))
    (fit fit' : ℕ → Ω → V d) (mf : ∀ n, Measurable (fit n)) (mf' : ∀ n, Measurable (fit' n))
    (minim : ∀ n w t, ∑ j, Extreme.checkLoss (S.p n)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    (minim' : ∀ n w t, ∑ j, Extreme.checkLoss (S.p n*m)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit' n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*m) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    (spacing : ∀ᶠ n in atTop, Q (m*S.p n)-Q (S.p n) =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*m)-β (S.p n))) :
    let D := fun n => designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*m)-β (S.p n))
    let estimated := fun n w => designFunctional (S.meanRow row n w) (fit' n w-fit n w)
    Converges P.toMeasure (fun n w => (S.rootCount n/D n)/(S.rootCount n/estimated n w)) 1 ∧
      Converges P.toMeasure (fun n w => estimated n w/D n) 1 ∧
      Tendsto (fun n => P.toMeasure {w | estimated n w = 0}) atTop (𝓝 0) := by
  intro D estimated
  let T := S.atLevel m (zero_lt_one.trans hm) mq
  let Xbar := S.meanRow row
  let t := fun n => β (S.p n*m)-β (S.p n)
  let g := fun n w => designFunctional (Xbar n w) (t n)
  let e := fun n w => designFunctional (Xbar n w) (fit n w-β (S.p n))
  let e' := fun n w => designFunctional (Xbar n w) (fit' n w-β (S.p n*m))
  have tight := S.projected_fit_tight row meas mK B bound rank (fun n => β (S.p n)) hβ fit mf minim hm
  have tight' := T.projected_fit_tight row meas mK B bound rank (fun n => β (S.p n*m)) hβ' fit' mf' minim' hm
  have sd : ∀ᶠ n in atTop, Q (m*S.p n)-Q (S.p n) = D n := spacing
  have hD : ∀ᶠ n in atTop, 0 < D n := (S.densities.gap_positive S.small hm).mp
    (sd.mono fun _ hn h => hn ▸ h)
  have pop : Converges P.toMeasure (fun n w => g n w/D n) 1 :=
    S.population_spacing_at_mean row meas B bound rank t D hD (Eventually.of_forall fun _ => rfl) (by
      filter_upwards [S.small.eventually S.cuts,T.small.eventually T.cuts,(tendsto_nhdsWithin_iff.mp S.small).2] with n h₁ h₂ hp x
      simp only [t,map_sub,← hβ,← hβ']
      exact sub_nonneg.mpr (ExtremalQR.KernelScores.ordered_cuts (h₁ x) (h₂ x)
        (le_mul_of_one_le_right (show 0 ≤ S.p n from le_of_lt hp) hm.le)))
  have L : Tendsto (fun n => (S.scale m n*D n)⁻¹) atTop (𝓝 0) := by
    apply S.rootCount_tendsto.inv_tendsto_atTop.congr'
    filter_upwards [sd,hD] with n hn hd
    rw [scale,hn,div_mul_cancel₀ _ hd.ne']
    rfl
  have U : Tendsto (fun n => (T.scale m n*D n)⁻¹) atTop (𝓝 0) := by
    have h := (shifted_reference_spacing S.densities S.small hm (zero_lt_one.trans hm)).mul T.rootCount_tendsto.inv_tendsto_atTop
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [sd,hD,T.densities.gap_positive T.small hm,T.rootCount_tendsto.eventually_gt_atTop 0] with n hn hd hg hr
    change ((Q (m*(S.p n*m))-Q (S.p n*m))/(Q (m*S.p n)-Q (S.p n)))*(T.rootCount n)⁻¹ =
      ((T.rootCount n/(Q (m*(S.p n*m))-Q (S.p n*m)))*(D n))⁻¹
    rw [hn]
    change 0 < Q (m*(S.p n*m))-Q (S.p n*m) at hg
    field_simp [hd.ne',hg.ne',hr.ne']
    ring
  have err (a : ℕ → ℝ) (f : ℕ → Ω → ℝ) (ta : BoundedInProb P.toMeasure (fun n w => a n*f n w))
      (ha : ∀ᶠ n in atTop, 0 < a n) (hs : Tendsto (fun n => (a n*D n)⁻¹) atTop (𝓝 0)) :
      Converges P.toMeasure (fun n w => f n w/D n) 0 := by
    apply (small_mul_tight hs ta).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [ha,hD] with n hn hd
    exact ae_of_all _ fun w => by field_simp [hn.ne',hd.ne']; ring
  have lo := err _ e tight (S.scale_eventually_pos hm) L
  have hi := err _ e' tight' (T.scale_eventually_pos hm) U
  let combine := fun x : (ℝ × ℝ) × ℝ => x.1.1-x.1.2+x.2
  have ratio : Converges P.toMeasure (fun n w => estimated n w/D n) 1 := by
    have h := map_const (pair_const (pair_const hi lo) pop) (g := combine) (by dsimp [combine]; fun_prop)
    apply h.congr' _ (ae_of_all _ fun _ => by simp [combine])
    apply Eventually.of_forall
    intro n
    apply ae_of_all
    intro w
    simp only [combine,e',e,g,t,estimated,Xbar,map_sub]
    ring
  refine ⟨?_,ratio,?_⟩
  · apply ratio.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [S.rootCount_tendsto.eventually_gt_atTop 0,hD] with n hr hd
    exact ae_of_all _ fun w => by simp [div_div_eq_mul_div]; field_simp [hr.ne',hd.ne']; ring
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ratio 1 zero_lt_one)
      (fun _ => zero_le _) (fun n => measure_mono ?_)
    intro w hw
    change estimated n w = 0 at hw
    change 1 ≤ dist (estimated n w/D n) 1
    simp [hw,Real.dist_eq]

end ExtremalQR.Curvature.IntermediateSample
