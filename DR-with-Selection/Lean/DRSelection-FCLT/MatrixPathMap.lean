import VectorIntervalGrid
import Mathlib.Analysis.NormedSpace.OperatorNorm.Mul

open MeasureTheory
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open scoped BigOperators BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointScore

/-- Entrywise multiplication and finite summation give a continuous linear
operator on path vectors with the uniform norm. The same operator acts on
continuous interval paths and on the ambient bounded path space. -/
noncomputable def matrixPathMap {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d k : ℕ}
    (B : Fin k → Fin d → A) : (Fin d → A) →L[ℝ] (Fin k → A) :=
  ContinuousLinearMap.pi fun j => ∑ i, ((ContinuousLinearMap.mul ℝ A (B j i)).comp
    (ContinuousLinearMap.proj i))

@[simp] theorem matrixPathMap_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d k : ℕ}
    (B : Fin k → Fin d → A) (x : Fin d → A) (j : Fin k) :
    matrixPathMap B x j = ∑ i, B j i * x i := by
  simp [matrixPathMap,ContinuousLinearMap.sum_apply]

theorem matrixPathMap_cont_apply {d k : ℕ} (B : Fin k → Fin d → C(Interval,ℝ))
    (x : Fin d → C(Interval,ℝ)) (j : Fin k) (t : Interval) :
    matrixPathMap B x j t = ∑ i, B j i t * x i t := by
  simp [ContinuousMap.sum_apply]

theorem matrixPathMap_bdd_apply {d k : ℕ} (B : Fin k → Fin d → Path)
    (x : Fin d → Path) (j : Fin k) (t : Time) :
    matrixPathMap B x j t = ∑ i, B j i t * x i t := by
  simp [BoundedContinuousFunction.sum_apply]

/-- Uniform-path linearization carries continuous paths to the embedded
continuous image of the same pointwise matrix transformation. -/
theorem matrixPathMap_embed {d k : ℕ} (B : Fin k → Fin d → C(Interval,ℝ))
    (x : Fin d → C(Interval,ℝ)) :
    matrixPathMap (fun j i => embed (B j i)) (vectorEmbed d x) =
      vectorEmbed k (matrixPathMap B x) := by
  funext j
  ext t
  rw [matrixPathMap_bdd_apply]
  change (∑ i, B j i t.val * x i t.val) = matrixPathMap B x j t.val
  exact (matrixPathMap_cont_apply B x j t.val).symm

end DRSelection.JointScore
