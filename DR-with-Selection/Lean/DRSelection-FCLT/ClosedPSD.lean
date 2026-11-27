import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-! The covariance matrix of a limiting finite Gaussian grid may be singular.
The real positive semidefinite cone is closed in the entrywise topology. -/
open Matrix Set Filter
open scoped Topology Matrix
namespace DRSelection.Inference

/-- Both symmetry and all the nonnegativity inequalities defining a real
positive semidefinite matrix are preserved under entrywise limits. -/
theorem isClosed_psd {ι : Type*} [Fintype ι] :
    IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
  change IsClosed ({A : Matrix ι ι ℝ | Aᴴ = A} ∩
     {A : Matrix ι ι ℝ | ∀ v : ι → ℝ, 0 ≤ dotProduct (star v) (A *ᵥ v)})
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter ?_
  rw [setOf_forall]
  apply isClosed_iInter
  intro v
  exact isClosed_le continuous_const
    (continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const))

theorem psd_of_tendsto {k : ℕ} {x : ℕ → Matrix (Fin k) (Fin k) ℝ} {a}
    (hx : ∀ n, (x n).PosSemidef) (h : Tendsto x atTop (𝓝 a)) : a.PosSemidef :=
  isClosed_psd.mem_of_tendsto h (.of_forall hx)

end DRSelection.Inference
