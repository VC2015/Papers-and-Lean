import SelectedDensitySample
import GaussianChartRoots
import GaussianScoreEquation

open Set MeasureTheory ProbabilityTheory Filter
open DRSelection.GaussianDyadic DRSelection.Fit DRSelection.Model DRSelection.StochasticZ
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.IntervalDR

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]

/-- Observed-law form of Assumption D.1 on a compact interval. Affine
coordinates place the threshold and the compact coefficient sets in unit
boxes. The kernel is the conditional law of selection and the recorded
outcome given the regressors. -/
structure Design (μ : ProbabilityMeasure Ω) (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (r q k : ℕ) where
  X : ℕ → Ω → Z × W
  measurableX : ∀ i, Measurable (X i)
  iid : iIndepFun X (μ : Measure Ω)
  law : ∀ i, (μ : Measure Ω).map (X i) = P ⊗ₘ κ
  D : Set W
  measurableD : MeasurableSet D
  Y : W → ℝ
  measurableY : Measurable Y
  M : ℝ
  nonnegM : 0 ≤ M
  density : Z → ℝ → ℝ
  selectedMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → ∀ᵐ z ∂P,
    (κ z).real (DRSelection.ScoreIncrements.band D Y l u) = (κ z).real D * ∫ v in Ioc l u, density z v
  densityBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → ∀ᵐ z ∂P,
    IntegrableOn (density z) (Ioc l u) ∧ ∀ v ∈ Ioc l u, 0 ≤ density z v ∧ density z v ≤ M
  reg : Z → Vec k
  measurableReg : Measurable reg
  support : Set (Vec k)
  compactSupport : IsCompact support
  inSupport : ∀ z, reg z ∈ support
  A : Fin 3 → Fin k → Fin (r+q) → ℝ
  a : Fin 3 → Fin k → ℝ
  selectionOnly : ∀ j l, A 1 j (Fin.natAdd r l) = 0
  π : Vec r
  θ : Interval → Vec q
  K₁ : Set (Vec r)
  K₂ : Set (Vec q)
  compact₁ : IsCompact K₁
  compact₂ : IsCompact K₂
  box₁ : ∀ x ∈ K₁, InBox x
  box₂ : ∀ x ∈ K₂, InBox x
  interior₁ : π ∈ interior K₁
  interior₂ : ∀ t, θ t ∈ interior K₂
  correctCells : ∀ t : Interval, CorrectCells P κ D Y t (fun z => indices A a (Fin.append π (θ t),reg z))
  identification : ∀ t x, x ∈ chartSet K₁ K₂ → (∀ i, populationEntry (P ⊗ₘ κ) A a (chartStage r q i)
    [Pi.single i 1] reg D Y t x = 0) → x = Fin.append π (θ t)
  firstHessian : Matrix.det (fun i j => populationEntry (P ⊗ₘ κ) (selectionDesign r q A) a .selection
    [Pi.single j 1,Pi.single i 1] reg D Y ⟨0,by norm_num⟩ π) ≠ 0
  secondHessian : ∀ t, Matrix.det (fun i j : Fin q => populationEntry (P ⊗ₘ κ) A a .outcome
    [Pi.single (Fin.natAdd r j) 1,Pi.single (Fin.natAdd r i) 1] reg D Y t (Fin.append π (θ t))) ≠ 0

variable {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ}

namespace Design

variable (s : Design μ P κ r q k)

noncomputable def sample : CellSample (μ : Measure Ω) (P ⊗ₘ κ) s.X s.D s.Y :=
  TwoStep.iidCellSample _ _ _ s.measurableX s.iid s.law s.D s.measurableD s.Y s.measurableY s.M s.nonnegM
    (TwoStep.selected_kernel_strip P κ s.D s.measurableD s.Y s.measurableY s.M s.nonnegM s.density
      s.selectedMass s.densityBound)

noncomputable def truth (t : Interval) := Fin.append s.π (s.θ t)

noncomputable def scoreCells (i : Fin (r+q)) :=
  TwoStep.gaussianRow s.A s.a (chartStage r q i) [Pi.single i 1] s.reg

noncomputable def jacobianCells (i j : Fin (r+q)) :=
  TwoStep.gaussianRow s.A s.a (chartStage r q i) [Pi.single j 1,Pi.single i 1] s.reg

end Design

/-- Each sample fit solves the two maximization problems in the common
compact chart. Both stages may use the same observations. -/
structure Estimator (s : Design μ P κ r q k) where
  selection : ℕ × Ω → Vec r
  outcome : ℕ × Ω → Interval → Vec q
  admissible : ∀ p, selection p ∈ s.K₁ ∧ ∀ t, outcome p t ∈ s.K₂
  maximizesSelection : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure Ω).toOuterMeasure),
    IsMaxOn (empiricalEntry (selectionDesign r q s.A) s.a .selection [] s.reg s.D s.Y s.X p ⟨0,by norm_num⟩)
      s.K₁ (selection p)
  maximizesOutcome : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure Ω).toOuterMeasure),
    ∀ t, IsMaxOn (fun x => empiricalEntry s.A s.a .outcome [] s.reg s.D s.Y s.X p t
      (Fin.append (selection p) x)) s.K₂ (outcome p t)

noncomputable def Estimator.fitted {s : Design μ P κ r q k} (e : Estimator s) (p : ℕ × Ω) (t : Interval) :=
  Fin.append (e.selection p) (e.outcome p t)

end DRSelection.IntervalDR
