import GaussianStackedFit
import FittedBlockFields
import PointwiseScoreFCLT

open Set Filter
open DRSelection.Model DRSelection.GaussianDyadic DRSelection.IntervalPaths
open DRSelection.JointBootstrap DRSelection.TwoStep
open scoped NNReal Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.Fit
variable {d r q : ℕ}

/-- The bounded-path representative of a coefficient curve uses its actual
point values whenever the curve is bounded. In particular every admissible
sample maximizer on the parameter box has this property. -/
noncomputable def chartPaths (f : Interval → Vec d) (i : Fin d) : Path :=
  boundedVersion (fun t => f t i)

theorem chartPaths_apply {f : Interval → Vec d} (h : ∀ t, InBox (f t)) (i : Fin d) (t : Time) :
    chartPaths f i t = f t.val i := by
  apply boundedVersion_agrees
  exact ⟨1, fun s => by simpa only [abs_of_nonneg (h s i).1] using (h s i).2⟩

theorem chartPaths_eval {f : Interval → Vec d} (h : ∀ t, InBox (f t)) (t : Interval) :
    values (chartPaths f) ⟨t⟩ = f t := funext fun i => chartPaths_apply h i ⟨t⟩

theorem chartPaths_firstBlock (u : Interval → Vec r) (v : Interval → Vec q) :
    firstBlock (chartPaths (fun t => Fin.append (u t) (v t))) = chartPaths u := by
  funext j
  change boundedVersion (fun t => Fin.append (u t) (v t) (Fin.castAdd q j)) = _
  simp only [Fin.append_left,chartPaths]

theorem chartPaths_secondBlock (u : Interval → Vec r) (v : Interval → Vec q) :
    secondBlock (chartPaths (fun t => Fin.append (u t) (v t))) = chartPaths v := by
  funext j
  change boundedVersion (fun t => Fin.append (u t) (v t) (Fin.natAdd r j)) = _
  simp only [Fin.append_right,chartPaths]

theorem chart_append_lipschitz (π : Vec r) (θ : Interval → Vec q)
    {T : ℝ≥0} (h : LipschitzWith T θ) : LipschitzWith T (fun t => Fin.append π (θ t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  apply (append_dist π π (θ s) (θ t)).trans
  simpa only [dist_self,max_eq_right dist_nonneg] using h.dist_le_mul s t

end DRSelection.Fit
