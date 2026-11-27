import FittedCellEquation
import IdentifiedCellFit
import LikelihoodMatrix
import PointwisePathInverse
import FeasibleMatrixFCLT
import GaussianRootLipschitz

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.JointScore DRSelection.IntervalPaths DRSelection.GaussianDyadic
open DRSelection.OuterWeak DRSelection.StochasticZ DRSelection.Fit DRSelection.Model
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

variable {Z W Ω : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω] {d k : ℕ}

/-- Represent the score rows and their derivatives by the actual derivatives
of the two Gaussian cell log likelihoods, in a common coefficient chart. -/
noncomputable def gaussianRow (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (cell : Fin 3) (x : Vec d) (z : Z) :=
  likelihoodEntry A a stage dirs cell (x,reg z)

/-- Each row selects the appropriate stage and a parameter direction.
For compact-admissible sample roots, the joint score law and the limiting
signed inverse of the actual population Jacobian yield the estimator FCLT. -/
theorem gaussian_score_equation_fclt
    (μ : ProbabilityMeasure Ω) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X (μ : Measure Ω))
    (law : ∀ i, (μ : Measure Ω).map (X i) = P)
    (D : Set W) (Y : W → ℝ) (data : CellSample (μ : Measure Ω) P X D Y)
    (reg : Z → Vec k) (mr : Measurable reg) (support : Set (Vec k)) (compact : IsCompact support)
    (range : ∀ z, reg z ∈ support)
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Fin d → Stage) (dir : Fin d → Vec d)
    (truth : Fin d → Path) (fit : ℕ → Ω → Fin d → Path)
    (K : Set (Vec d)) (hK : IsCompact K) (box : ∀ x ∈ K, InBox x)
    (inside : ∀ t, values truth ⟨t⟩ ∈ K)
    (admit : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ t : Interval, values (fit p.1 p.2) ⟨t⟩ ∈ K)
    (center : ∀ t i, population P D Y (gaussianRow A a (stage i) [dir i] reg) t (values truth ⟨t⟩) = 0)
    (unique : ∀ t x, x ∈ K → (∀ i, population P D Y (gaussianRow A a (stage i) [dir i] reg) t x = 0) →
      x = values truth ⟨t⟩)
    (root : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ t i, empiricalCell X D Y (gaussianRow A a (stage i) [dir i] reg) p t (values (fit p.1 p.2) ⟨t⟩) = 0)
    (nonsing : ∀ t : Interval, Matrix.det (fun i j => population P D Y
      (gaussianRow A a (stage i) [Pi.single j 1,dir i] reg) t (values truth ⟨t⟩)) ≠ 0) :
    ∃ (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) (H : Fin d → Fin d → C(Interval,ℝ))
      (hn : ∀ t, (pathMatrix H t).det ≠ 0),
      (∀ t i j, H i j t = population P D Y (gaussianRow A a (stage i) [Pi.single j 1,dir i] reg) t (values truth ⟨t⟩)) ∧
      IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧
      GaussianKernelLaw ν (scoreKernel P (fun i t =>
        DRSelection.ScoreIncrements.score D Y (gaussianRow A a (stage i) [dir i] reg) t (values truth ⟨t⟩))) ∧
      ∀ g : (Fin d → Path) →ᵇ ℝ,
        let M := embeddedMatrixOp (inversePathField H hn)
        let γ := (ν : Measure (Fin d → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed d)
        let T := fun (n : ℕ) w => Real.sqrt n • (fit n w-truth)
        Tendsto (fun n => upper μ (fun w => g (T n w))) atTop (𝓝 (∫ z, g (-M z) ∂γ)) ∧
        Tendsto (fun n => lower μ (fun w => g (T n w))) atTop (𝓝 (∫ z, g (-M z) ∂γ)) := by
  let θ := fun t : Interval => values truth ⟨t⟩
  obtain ⟨L,lip⟩ := gaussian_root_lipschitz P D data.hD Y data.hY data.M data.hM data.stripMass A a stage dir
    reg mr support compact range K hK box θ inside center unique nonsing
  let c := fun i => gaussianRow A a (stage i) [dir i] reg
  let B := fun i j => gaussianRow A a (stage i) [Pi.single j 1,dir i] reg
  let hc i : CellRegular (c i) := regular_likelihood_entries A a (stage i) [dir i] reg mr support compact range
  let hb i j : CellRegular (B i j) := regular_likelihood_entries A a (stage i) _ reg mr support compact range
  have hbox (t) : InBox (θ t) := box _ (inside t)
  let G := fun i => cellCoordinate data (c i) (hc i) θ hbox lip
  let H : Fin d → Fin d → C(Interval,ℝ) := fun i j =>
    ⟨fun t => population P D Y (B i j) t (θ t), (population_continuousOn P D data.hD Y data.hY data.M
      data.hM data.stripMass (B i j) (hb i j)).comp_continuous (continuous_id.prodMk lip.continuous)
        (fun t => ⟨mem_univ _,hbox t⟩)⟩
  have hn (t) : (pathMatrix H t).det ≠ 0 := nonsing t
  obtain ⟨ν,tight,marg⟩ := oracle_marginals_exist P G
  have eq (i : Fin d) (t : Interval) : (G i).eval t = DRSelection.ScoreIncrements.score D Y (c i) t (θ t) :=
    cellCoordinate_eval data (c i) (hc i) θ hbox lip t
  have gauss := DRSelection.JointBootstrap.kernel_of_oracle_marginals P G ν marg
  refine ⟨ν,H,hn,fun _ _ _ => rfl,tight,?_,?_⟩
  · have he : (fun i => (G i).eval) = (fun i (t : Interval) => DRSelection.ScoreIncrements.score D Y (c i) t (θ t)) :=
      funext fun i => funext (eq i)
    rwa [he] at gauss
  have con := uniform_cell_root (μ : Measure Ω) P X D Y data c hc K hK box θ inside center unique _ admit root
  apply (fitted_cell_equation_fclt μ P X mX ind law D Y data G ν marg c B hb truth fit hbox
    (admit.mono (fun p h t => box _ (h t))) con eq _ root _ (fun i j => embed (H i j)) (fun _ _ _ => rfl)
    _ (matrixPathMap_inverse_left H hn)).2
  · intro i t
    rw [eq]
    exact center t i
  · intro p t x
    exact sample_score_fderiv A a stage (fun i => [dir i]) reg D Y t x X p.1 p.2

end DRSelection.TwoStep
