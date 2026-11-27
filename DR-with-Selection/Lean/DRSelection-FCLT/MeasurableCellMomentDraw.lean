import CovariateScoreBlock
import CellEquationDraw

open MeasureTheory Finset
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.JointBootstrap
open DRSelection.OracleBootstrap DRSelection.JointScore DRSelection.TwoStep DRSelection.Fit
noncomputable section
namespace DRSelection.ScoreCovariates

/-- The cell update and the covariate bootstrap both depend continuously
on the finite vector of realized weights for fixed observations. Their
joint section is therefore Borel measurable in the uniform path topology. -/
theorem measurable_cell_moment_draw {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]
    {P : Measure (Z × W)} {d k : ℕ} {e : Fin (d+k) → ℕ}
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (c : Fin d → Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (C : BlockCells d d d Z) (fit : ℕ → O → Fin d → Path)
    (g : (i : Fin (d+k)) → Coordinate (e i) (Z × W) P)
    {n : ℕ} (o : O) {V : Type*} [MeasurableSpace V] (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i)) :
    Measurable (fun v => Fin.append (cellEquationDraw X D Y c C fit o w v)
      (secondBlock (a:=d) (b:=k) (multiplierPaths P g X n o w v))) := by
  let z : Fin n → (Fin n → ℝ) → ℝ := fun i v => v i
  have cont {l : ℕ} (r : Fin l → Fin n → Path) : Continuous (jointPathSum r z) := by
    unfold jointPathSum pathSum z
    fun_prop
  let F := fun v => Fin.append (cellEquationDraw X D Y c C fit o z v)
    (secondBlock (a:=d) (b:=k) (multiplierPaths P g X n o z v))
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    induction i using Fin.addCases with
    | left i =>
      simpa only [F,Fin.append_left] using (continuous_apply i).comp
        ((matrixPathMap (-(sampleInverseField X D Y C fit n o))).continuous.comp (cont _))
    | right i =>
      simpa only [F,Fin.append_right,secondBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply] using
        (continuous_apply (Fin.natAdd d i)).comp (cont (fun c j => (g c).response (X j.val o)))
  exact hc.measurable.comp (measurable_pi_lambda _ mw)

end DRSelection.ScoreCovariates
