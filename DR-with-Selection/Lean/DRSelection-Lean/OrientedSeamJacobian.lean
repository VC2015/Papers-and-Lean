import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open Matrix
namespace DRSelection.Univalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant lemma in a basis-independent form, including dimension zero. -/
theorem det_id_rank_one (n : E →ₗ[ℝ] ℝ) (w : E) :
    LinearMap.det (LinearMap.id + n.smulRight w) = 1 + n w := by
  classical
  let b := Module.finBasis ℝ E
  have mat : LinearMap.toMatrix b b (n.smulRight w) =
      Matrix.replicateCol Unit (fun i => b.repr w i) * Matrix.replicateRow Unit (fun j => n (b j)) := by
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,mat,Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  change (∑ i, n (b i) * b.repr w i) = n w
  conv_rhs => rw [← b.sum_repr w,map_sum]
  simp [mul_comm]

/-- Two coherently oriented isomorphisms agreeing on a hyperplane differ
by a rank-one update with a strictly positive normal factor. -/
theorem oriented_seam_rank_one (A B : E ≃L[ℝ] E) (n : E →L[ℝ] ℝ)
    (normal : ∃ h, n h=1) (agree : ∀ z, n z=0 → A z=B z)
    (posA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)
    (posB : 0 < LinearMap.det B.toLinearEquiv.toLinearMap) :
    ∃ w : E, 0 < 1+n w ∧ ∀ x, B x = A (x+n x • w) := by
  obtain ⟨h,hh⟩ := normal
  let w := A.symm (B h) - h
  have rep (x : E) : B x = A (x+n x • w) := by
    have hz : n (x - n x • h) = 0 := by simp [hh]
    have he := agree _ hz
    simp only [map_sub,map_smul] at he
    simp only [w,map_add,map_smul,map_sub,A.apply_symm_apply,smul_sub]
    calc
      B x = (B x - n x • B h) + n x • B h := by abel
      _ = (A x - n x • A h) + n x • B h := by rw [← he]
      _ = _ := by abel
  let T : E →ₗ[ℝ] E := LinearMap.id + n.toLinearMap.smulRight w
  have lin : B.toLinearEquiv.toLinearMap = A.toLinearEquiv.toLinearMap.comp T := LinearMap.ext rep
  have delta : LinearMap.det B.toLinearEquiv.toLinearMap =
      LinearMap.det A.toLinearEquiv.toLinearMap * (1+n w) := by
    rw [lin,LinearMap.det_comp]
    congr 1
    exact det_id_rank_one _ _
  exact ⟨w,pos_of_mul_pos_right (delta ▸ posB) posA.le,rep⟩

end DRSelection.Univalence
