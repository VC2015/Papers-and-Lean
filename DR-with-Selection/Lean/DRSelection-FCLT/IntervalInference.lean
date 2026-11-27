import IntervalSelectionDesign
import CommonCellEquation
import ChartPaths
import GaussianBlockJacobian
import CellCovariateRemainders

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Fit DRSelection.Model DRSelection.TwoStep DRSelection.IntervalPaths
open DRSelection.JointScore DRSelection.GaussianDyadic DRSelection.JointBootstrap
open DRSelection.StochasticZ
open scoped ProbabilityTheory Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ}

variable (s : Design μ P κ r q k) (e : Estimator s)

/-- Root-n scaled errors of the actual two-stage sample maximizers. -/
noncomputable def estimatedChange (n : ℕ) (o : Ω) : Fin (r+q) → Path :=
  Real.sqrt n • (chartPaths (e.fitted (n,o)) - chartPaths s.truth)

/-- The feasible draw applies the negative inverse of the sample Jacobian
to scores evaluated at the fitted coefficients, using one centered
observation weight for both stages and all thresholds. -/
noncomputable def multiplierChange {n : ℕ} {V : Type*} (w : Fin n → V → ℝ) (o : Ω) : V → Fin (r+q) → Path :=
  cellEquationDraw s.X s.D s.Y s.scoreCells s.jacobianCells (fun n o => chartPaths (e.fitted (n,o))) o w

noncomputable def populationJacobian (t : Interval) : Matrix (Fin (r+q)) (Fin (r+q)) ℝ :=
  fun i j => population (P ⊗ₘ κ) s.D s.Y (s.jacobianCells i j) t (s.truth t)

noncomputable def populationScores (i : Fin (r+q)) (t : Interval) :=
  DRSelection.ScoreIncrements.score s.D s.Y (s.scoreCells i) t (s.truth t)

/-- The ordinary process and the multiplier process admit simultaneous
linear approximations on the same data and multiplier draws. This stronger
statement is needed when covariate moments are appended to the estimator. -/
theorem fitted_interval_experiment
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ t, (pathMatrix H t).det ≠ 0)
      (Λ : ProbabilityMeasure (Fin (r+q) → C(Interval,ℝ))),
      (∀ i t, (G i).eval t = populationScores s i t) ∧
      (∀ t, pathMatrix H t = populationJacobian s t) ∧
      IsTightMeasureSet {(Λ : Measure (Fin (r+q) → C(Interval,ℝ)))} ∧
      GaussianKernelLaw Λ (sandwichKernel (-(inversePathField H hn)) (scoreKernel (P ⊗ₘ κ) (populationScores s))) ∧
      CommonEquationLaw (μ : Measure Ω) Q (estimatedChange s e) (fun n o => multiplierChange s e (w n) o)
        ((Λ : Measure (Fin (r+q) → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed (r+q))) ∧
      (∀ δ > 0, Tendsto (fun n => (μ : Measure Ω) {o | δ ≤ dist
        (embeddedMatrixOp (-(inversePathField H hn)) (ordinaryPaths (P ⊗ₘ κ) G s.X n o))
        (estimatedChange s e n o)}) atTop (𝓝 0)) ∧
      (∀ δ > 0, DRSelection.Bootstrap.VanishesInOuterProbability (fun _ => (μ : Measure Ω))
        (fun n o => (Q n).real {v | δ < dist (multiplierChange s e (w n) o v)
          (embeddedMatrixOp (-(inversePathField H hn)) (oracleStack G s.X o (w n) v))})) := by
  have ns (t : Interval) : (populationJacobian s t).det ≠ 0 := by
    have decomp := gaussian_chart_det (P ⊗ₘ κ) s.A s.a s.selectionOnly s.reg s.D s.Y t s.π (s.θ t)
    change (chartMeanJacobian s.A s.a s.reg s.D s.Y _ t (Fin.append s.π (s.θ t))).det ≠ 0
    rw [decomp]
    apply mul_ne_zero s.firstHessian
    simpa only [Matrix.submatrix,chartMeanJacobian,chartStage_right] using s.secondHessian t
  let ξ := s.truth
  let f := e.fitted
  obtain ⟨hk,kbox,truthIn,_fIn,center,roots,_ct,con⟩ := gaussian_chart_roots_from_design
    (μ : Measure Ω) P κ s.X s.D s.Y s.sample s.reg s.measurableReg s.support s.compactSupport s.inSupport
    s.A s.a s.selectionOnly s.π s.θ s.K₁ s.K₂ s.compact₁ s.box₁ s.interior₁ s.compact₂ s.box₂ s.interior₂
    _ s.firstHessian s.correctCells s.identification e.selection e.outcome (Eventually.of_forall e.admissible)
    e.maximizesSelection e.maximizesOutcome
  have bθ (t : Interval) : InBox (ξ t) := kbox _ (truthIn t)
  have bf (p : ℕ × Ω) (t : Interval) : InBox (f p t) :=
    kbox _ (append_mem_chartSet (e.admissible p).1 ((e.admissible p).2 t))
  obtain ⟨L,lip⟩ := gaussian_root_lipschitz (P ⊗ₘ κ) s.D s.measurableD s.Y s.measurableY s.M s.nonnegM
    s.sample.stripMass s.A s.a (chartStage r q) (fun i => Pi.single i 1) s.reg s.measurableReg s.support
    s.compactSupport s.inSupport _ hk kbox ξ truthIn center s.identification ns
  let hc i : CellRegular (s.scoreCells i) := regular_likelihood_entries s.A s.a (chartStage r q i) [_]
    s.reg s.measurableReg s.support s.compactSupport s.inSupport
  let hb i j : CellRegular (s.jacobianCells i j) := regular_likelihood_entries s.A s.a (chartStage r q i) [_,_]
    s.reg s.measurableReg s.support s.compactSupport s.inSupport
  let G := fun i => cellCoordinate s.sample (s.scoreCells i) (hc i) ξ bθ lip
  let H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ) := fun i j =>
    ⟨fun t => populationJacobian s t i j, (population_continuousOn (P ⊗ₘ κ) s.D s.measurableD s.Y s.measurableY
      s.M s.nonnegM s.sample.stripMass (s.jacobianCells i j) (hb i j)).comp_continuous (continuous_id.prodMk lip.continuous)
        (fun t => ⟨mem_univ _,bθ t⟩)⟩
  have hn (t) : (pathMatrix H t).det ≠ 0 := ns t
  obtain ⟨ν,tight,marg⟩ := oracle_marginals_exist (P ⊗ₘ κ) G
  have eq (i : Fin (r+q)) (t : Interval) : (G i).eval t = populationScores s i t :=
    cellCoordinate_eval s.sample _ (hc i) ξ bθ lip t
  let Λ := ν.map (matrixPathMap (-(inversePathField H hn))).continuous.measurable.aemeasurable
  obtain ⟨tlimit,glimit,ambient⟩ := equationTarget_gaussian (P ⊗ₘ κ) G ν marg H hn
  rw [show (fun i => (G i).eval) = populationScores s from funext fun i => funext (eq i)] at glimit
  have vt (t : Interval) := chartPaths_eval bθ t
  have vf (p : ℕ × Ω) (t : Interval) := chartPaths_eval (bf p) t
  let fit := fun (n : ℕ) (o : Ω) => chartPaths (f (n,o))
  let truth := chartPaths ξ
  have vbox (t : Interval) : InBox (values truth ⟨t⟩) := by rw [vt]; exact bθ t
  have vct : Continuous (fun t : Interval => values truth ⟨t⟩) := by simpa only [truth,vt] using lip.continuous
  have vfit n o (t : Interval) : InBox (values (fit n o) ⟨t⟩) := by rw [vf]; exact bf _ _
  have vcon : TendstoUniformly (fun (p : ℕ × Ω) (t : Interval) => values (fit p.1 p.2) ⟨t⟩)
      (fun t => values truth ⟨t⟩) (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)) := by
    simpa only [fit,truth,vf,vt] using con
  have ix (i : Fin (r+q)) : (G i).θ = fun t => values truth ⟨t⟩ := (funext vt).symm
  have row (i : Fin (r+q)) (t : Interval) (x : Vec (r+q)) (hx : InBox x) :=
    cellCoordinate_box s.sample _ (hc i) ξ bθ lip x hx (t:ℝ)
  have zero (i : Fin (r+q)) (t : Interval) : (∫ v, (G i).eval t v ∂(P ⊗ₘ κ)) = 0 := by
    rw [eq]; exact center t i
  have rz : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ (t : Interval) i, empiricalCell s.X s.D s.Y (s.scoreCells i) p t (values (fit p.1 p.2) ⟨t⟩) = 0 := by
    simpa only [fit,vf] using roots
  have jac (p : ℕ × Ω) (t : Interval) (x : Vec (r+q)) := sample_score_fderiv s.A s.a (chartStage r q)
    (fun i => [Pi.single i 1]) s.reg s.D s.Y t x s.X p.1 p.2
  have hH (i j : Fin (r+q)) (t : Interval) : H i j t =
      population (P ⊗ₘ κ) s.D s.Y (s.jacobianCells i j) t (values truth ⟨t⟩) := by rw [vt]; rfl
  have common := common_cell_equation_fclts μ (P ⊗ₘ κ) s.X s.measurableX s.iid s.law s.D s.Y s.sample G ν marg
    s.scoreCells s.jacobianCells hb truth fit vbox vct vfit vcon ix row zero rz jac H hH hn Q w mw wi wn
  rw [ambient] at common
  have reps := cell_equation_remainders μ (P ⊗ₘ κ) s.X s.measurableX s.iid s.law s.D s.Y s.sample G
    s.scoreCells s.jacobianCells hb truth fit vbox vct vfit vcon ix row zero rz jac H hH hn Q w mw wi wn
  exact ⟨G,H,hn,Λ,eq,fun _ => rfl,tlimit,glimit,common,reps⟩

/-- Joint sampling and feasible multiplier limits for the two fitted
Gaussian likelihoods. The finite-dimensional marginals of the score law
use the common data row. The estimator law is its signed inverse image. -/
theorem fitted_interval_limits
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ t, (pathMatrix H t).det ≠ 0)
      (Λ : ProbabilityMeasure (Fin (r+q) → C(Interval,ℝ))),
      (∀ t, pathMatrix H t = populationJacobian s t) ∧
      IsTightMeasureSet {(Λ : Measure (Fin (r+q) → C(Interval,ℝ)))} ∧
      GaussianKernelLaw Λ (sandwichKernel (-(inversePathField H hn)) (scoreKernel (P ⊗ₘ κ) (populationScores s))) ∧
      CommonEquationLaw (μ : Measure Ω) Q (estimatedChange s e) (fun n o => multiplierChange s e (w n) o)
        ((Λ : Measure (Fin (r+q) → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed (r+q))) := by
  obtain ⟨_,H,hn,Λ,_,hH,tight,gauss,law,_,_⟩ := fitted_interval_experiment s e Q w mw wi wn
  exact ⟨H,hn,Λ,hH,tight,gauss,law⟩

end DRSelection.IntervalDR
