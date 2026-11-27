import FittedBlockFields
import FittedCellEquation
import FittedBlockConvergence
import PointwisePathInverse

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.JointScore DRSelection.Bootstrap
open DRSelection.FCLT.Brackets DRSelection.TwoStep DRSelection.ScoreIncrements DRSelection.Fit
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap
variable {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W] {d : ℕ}

/-- A real path identical to a bounded path has exactly that representative. -/
theorem boundedVersion_eq_path (f : Interval → ℝ) (z : Path) (e : ∀ t, f t = z ⟨t⟩) :
    boundedVersion f = z := by
  ext t
  rw [boundedVersion_agrees ⟨‖z‖,fun s => by rw [e]; exact z.norm_coe_le_norm _⟩,e]

/-- The empirical inverse score Jacobian evaluated at the estimated
parameter in each observed three-cell score equation. -/
noncomputable def sampleInverseField (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (B : BlockCells d d d Z) (fit : ℕ → O → Fin d → Path) (n : ℕ) (o : O) (i j : Fin d) : Path :=
  boundedVersion (fun t => (empiricalBlock X D Y B (fun a s => values (fit a.1 a.2) ⟨s⟩) (n,o) t)⁻¹ i j)

/-- Algorithmic multiplier draw computed from the actual observed-cell
score at the fitted parameter, sharing one Gaussian weight per trial. -/
noncomputable def cellEquationDraw (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (c : Fin d → Fin 3 → (Fin d → ℝ) → Z → ℝ) (B : BlockCells d d d Z)
    (fit : ℕ → O → Fin d → Path) {n : ℕ} (o : O) {V : Type*} (w : Fin n → V → ℝ) (v : V) : Fin d → Path :=
  matrixPathMap (-(sampleInverseField X D Y B fit n o)) (jointPathSum (fun a i =>
    boundedVersion (fun t => score D Y (c a) t (values (fit n o) ⟨t⟩) (X i.val o))) w v)

omit [MeasurableSpace O] in
theorem cellEquationDraw_eq {P : Measure (Z × W)}
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (c : Fin d → Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (B : BlockCells d d d Z) (G : Fin d → OracleCoordinate d (Z × W) P) (fit : ℕ → O → Fin d → Path)
    (box : ∀ n o t, InBox (values (fit n o) ⟨t⟩))
    (row : ∀ i (t : Interval) x, InBox x →
      marked ((G i).a x) ((G i).b x) (G i).D (G i).Y t.val = score D Y (c i) t x)
    {n : ℕ} (o : O) {V : Type*} (w : Fin n → V → ℝ) :
    cellEquationDraw X D Y c B fit o w = fun v => matrixPathMap (-sampleInverseField X D Y B fit n o)
      (fittedStack G X o (fun _ t => values (fit n o) ⟨t⟩) (fun _ => box n o) w v) := by
  funext v
  unfold cellEquationDraw
  apply congrArg (matrixPathMap _)
  apply congrArg (fun f => jointPathSum f w v)
  funext a i
  apply boundedVersion_eq_path
  intro t
  exact congrFun (row a t _ (box n o t)).symm (X i.val o)

theorem matrixPathMap_neg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {p q : ℕ}
    (B : Fin p → Fin q → A) : matrixPathMap (-B) = -matrixPathMap B := by
  ext x i
  simp [matrixPathMap_apply,Finset.sum_neg_distrib]

/-- Ordinary weak convergence of the fitted root and conditional
bounded-Lipschitz convergence of the feasible algorithm to the same law. -/
structure CommonEquationLaw (μ : Measure O) {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) (T : ℕ → O → Fin d → Path) (B : ∀ n, O → V n → Fin d → Path)
    (γ : Measure (Fin d → Path)) : Prop where
  ordinary : ∀ g : (Fin d → Path) →ᵇ ℝ,
    Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun o => g (T n o))) atTop (𝓝 (∫ z, g z ∂γ)) ∧
    Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun o => g (T n o))) atTop (𝓝 (∫ z, g z ∂γ))
  multiplier : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (B n o) γ)

noncomputable def equationTarget (ν : Measure (Fin d → C(Interval,ℝ))) (H : Fin d → Fin d → C(Interval,ℝ))
    (hn : ∀ t, (pathMatrix H t).det ≠ 0) : Measure (Fin d → Path) :=
  (ν.map (VectorIntervalGrid.vectorEmbed d)).map (-(embeddedMatrixOp (inversePathField H hn)))

end DRSelection.JointBootstrap
