import IntervalInference
import GaussianChartMoments
import SecondStepProjection

/-! The second-stage fitted coefficient process and its feasible multiplier
draw have the same continuous Gaussian limit. The covariance uses the
actual two Hessians, the cross-Jacobian and the two-threshold score moment. -/
open Set Filter MeasureTheory ProbabilityTheory Matrix
open DRSelection.Fit DRSelection.Model DRSelection.TwoStep DRSelection.IntervalPaths
open DRSelection.JointScore DRSelection.GaussianDyadic DRSelection.JointBootstrap DRSelection.VectorIntervalGrid
open scoped ProbabilityTheory Topology BoundedContinuousFunction Matrix
noncomputable section
namespace DRSelection.IntervalDR
variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ}

theorem fitted_interval_second_limits (s : Design μ P κ r q k) (e : Estimator s)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ (J : Fin q → Fin r → C(Interval,ℝ)) (H₂ : Fin q → Fin q → C(Interval,ℝ))
      (hn₂ : ∀ t, (pathMatrix H₂ t).det ≠ 0) (Λ₂ : ProbabilityMeasure (Fin q → C(Interval,ℝ))),
      (∀ t i j, J i j t = populationJacobian s t (Fin.natAdd r i) (Fin.castAdd q j)) ∧
      (∀ t i j, H₂ i j t = populationJacobian s t (Fin.natAdd r i) (Fin.natAdd r j)) ∧
      IsTightMeasureSet {(Λ₂ : Measure (Fin q → C(Interval,ℝ)))} ∧
      GaussianKernelLaw Λ₂ (secondStepKernel s.actualFirstHessian⁻¹ J (inversePathField H₂ hn₂)
        (rawSecondMoment (P ⊗ₘ κ) s.actualSecondScore)) ∧
      CommonEquationLaw (μ : Measure Ω) Q (fun n o => Real.sqrt n • (chartPaths (e.outcome (n,o))-chartPaths s.θ))
        (fun n o v => secondBlock (a:=r) (b:=q) (multiplierChange s e (w n) o v))
        ((Λ₂ : Measure (Fin q → C(Interval,ℝ))).map (vectorEmbed q)) := by
  obtain ⟨H,hn,Λ,actual,_,law,limit⟩ := fitted_interval_limits s e Q w mw wi wn
  let J := fun i j => H (Fin.natAdd r i) (Fin.castAdd q j)
  let V := fun i j => H (Fin.natAdd r i) (Fin.natAdd r j)
  let U := s.actualFirstHessian
  let avg := fun f : Z × W → ℝ => ∫ w, f w ∂P ⊗ₘ κ
  have actual' (t : Interval) : pathMatrix H t = chartMeanJacobian s.A s.a s.reg s.D s.Y avg t (s.truth t) := actual t
  have hU : U.det ≠ 0 := s.firstHessian
  have hV (t : Interval) : (pathMatrix V t).det ≠ 0 := by
    change ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.natAdd r)).det ≠ 0
    rw [actual']
    simpa only [Matrix.submatrix,chartMeanJacobian,chartStage_right] using s.secondHessian t
  have symU : Uᵀ = U := firstMeanHessian_symmetric _ _ _ _ _ _ _
  have symV (t : Interval) : (pathMatrix V t)ᵀ = pathMatrix V t := by
    change ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.natAdd r))ᵀ = _
    change _ = (pathMatrix H t).submatrix (Fin.natAdd r) (Fin.natAdd r)
    rw [actual']
    exact secondMeanHessian_symmetric _ _ _ _ _ _ _ _
  have decomp (t : Interval) : pathMatrix H t = lowerChart U (pathMatrix J t) (pathMatrix V t) := by
    change pathMatrix H t = lowerChart U
      ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.castAdd q)) ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.natAdd r))
    rw [actual']
    simpa only [firstCoordinates_append] using
      gaussian_chart_jacobian s.A s.a s.selectionOnly s.reg s.D s.Y avg (by simp [avg]) t (Fin.append s.π (s.θ t))
  have raw : scoreKernel (P ⊗ₘ κ) (populationScores s) =
      twoStepRawKernel U (rawSecondMoment (P ⊗ₘ κ) s.actualSecondScore) := s.actual_score_kernel
  rw [raw] at law
  let Λ₂ : ProbabilityMeasure (Fin q → C(Interval,ℝ)) := Λ.map (secondBlock (a:=r) (b:=q) (A:=C(Interval,ℝ))).continuous.measurable.aemeasurable
  have gaussian := lower_sandwich_D22 (r:=r) (q:=q) (Λ : Measure (Fin (r+q) → C(Interval,ℝ))) H hn U J V (rawSecondMoment (P ⊗ₘ κ) s.actualSecondScore) hU hV symU symV decomp law
  refine ⟨J,V,hV,Λ₂,fun t i j => congrFun (congrFun (actual t) _) _,fun t i j => congrFun (congrFun (actual t) _) _,
    ?_,?_,?_⟩
  · exact isTightMeasureSet_singleton
  · exact gaussian
  · have projected := projected_common_law (r:=r) (q:=q) (μ : Measure Ω) Q _ _ (Λ : Measure _) limit
    have projection (n) (o) : secondBlock (a:=r) (b:=q) (estimatedChange s e n o) =
        Real.sqrt n • (chartPaths (e.outcome (n,o))-chartPaths s.θ) := by
      rw [estimatedChange,map_smul,map_sub]
      change _ • (secondBlock (chartPaths (fun t => Fin.append (e.selection (n,o)) (e.outcome (n,o) t))) -
        secondBlock (chartPaths (fun t => Fin.append s.π (s.θ t)))) = _
      rw [chartPaths_secondBlock,chartPaths_secondBlock]
    simp_rw [projection] at projected
    exact projected

end DRSelection.IntervalDR
