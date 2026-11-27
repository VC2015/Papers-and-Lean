import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Where the nearest-point projection onto a polytope agrees with
projection onto the affine span of a face, its linear part is the
orthogonal projection onto the face's tangent space. The determinant
of the normal map there is exactly the determinant of the Jacobian
compressed to that tangent space. -/

open Filter Set Topology
noncomputable section
namespace DRSelection.FaceJacobian

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

theorem det_id_add_comp (U : T →ₗ[ℝ] E) (V : E →ₗ[ℝ] T) :
    LinearMap.det (LinearMap.id + U.comp V) = LinearMap.det (LinearMap.id + V.comp U) := by
  classical
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ T
  rw [← LinearMap.det_toMatrix b,← LinearMap.det_toMatrix c]
  rw [map_add,map_add,LinearMap.toMatrix_id,LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b,LinearMap.toMatrix_comp c b c]
  exact Matrix.det_one_add_mul_comm _ _

/-- If the tangent projection is a left inverse to its inclusion,
the full normal-map determinant reduces to the tangent determinant.
This equality also covers vertices and the full-dimensional face. -/
theorem det_normal_eq_tangent (A : E →ₗ[ℝ] E) (i : T →ₗ[ℝ] E) (p : E →ₗ[ℝ] T)
    (left : ∀ t, p (i t) = t) :
    LinearMap.det (A.comp (i.comp p) + LinearMap.id - i.comp p) =
      LinearMap.det (p.comp (A.comp i)) := by
  let U := (A-LinearMap.id).comp i
  have linE : A.comp (i.comp p) + LinearMap.id - i.comp p = LinearMap.id + U.comp p := by
    ext x
    simp [U]; abel
  have linT : LinearMap.id + p.comp U = p.comp (A.comp i) := by
    ext x
    simp [U,left]
  rw [linE,det_id_add_comp,linT]

end DRSelection.FaceJacobian

namespace DRSelection.FaceJacobian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The affine projection is written using a point of the face and its
tangent subspace. -/
noncomputable def affineFace (T : Submodule ℝ E) (c x : E) : E := c + (T.orthogonalProjection (x-c) : E)

noncomputable def ambientProjection (T : Submodule ℝ E) : E →L[ℝ] E := T.subtypeL.comp T.orthogonalProjection

theorem affineFace_strict (T : Submodule ℝ E) (c x : E) :
    HasStrictFDerivAt (affineFace T c) (ambientProjection T) x := by
  have h : HasStrictFDerivAt (fun y : E => y-c) (ContinuousLinearMap.id ℝ E) x :=
    (hasStrictFDerivAt_id x).sub_const c
  change HasStrictFDerivAt (fun y => c + ambientProjection T (y-c)) _ x
  simpa only [ContinuousLinearMap.comp_id] using
    (((ambientProjection T).hasStrictFDerivAt.comp x h).const_add c)

theorem normal_map_strict (T : Submodule ℝ E) (c x : E) (P f : E → E)
    (face : P =ᶠ[𝓝 x] affineFace T c) {A : E →L[ℝ] E} (smooth : HasStrictFDerivAt f A (P x)) :
    HasStrictFDerivAt (fun y => f (P y) + y - P y)
      (A.comp (ambientProjection T) + ContinuousLinearMap.id ℝ E - ambientProjection T) x := by
  have hp := (affineFace_strict T c x).congr_of_eventuallyEq face.symm
  exact ((smooth.comp x hp).add (hasStrictFDerivAt_id x)).sub hp

/-- On an open face cell a positive tangential determinant gives a
positive ordinary Jacobian determinant for the normal map. -/
theorem normal_jacobian_pos (T : Submodule ℝ E) (c x : E) (P f : E → E)
    (face : P =ᶠ[𝓝 x] affineFace T c) {A : E →L[ℝ] E} (smooth : HasStrictFDerivAt f A (P x))
    (positive : 0 < LinearMap.det (T.orthogonalProjection.toLinearMap.comp
      (A.toLinearMap.comp T.subtype))) :
    0 < LinearMap.det (fderiv ℝ (fun y => f (P y) + y - P y) x).toLinearMap := by
  rw [(normal_map_strict T c x P f face smooth).hasFDerivAt.fderiv]
  change 0 < LinearMap.det (A.toLinearMap.comp (T.subtype.comp T.orthogonalProjection.toLinearMap)
    + LinearMap.id - T.subtype.comp T.orthogonalProjection.toLinearMap)
  rw [det_normal_eq_tangent A.toLinearMap T.subtype T.orthogonalProjection.toLinearMap
    (fun t : T => T.orthogonalProjection_mem_subspace_eq_self t)]
  exact positive

/-- The inverse function theorem gives a local homeomorphism on such a
face cell; the nonsmooth interfaces between cells require a separate
argument. -/
theorem normal_local_homeomorph (T : Submodule ℝ E) (c x : E) (P f : E → E)
    (face : P =ᶠ[𝓝 x] affineFace T c) {A : E →L[ℝ] E} (smooth : HasStrictFDerivAt f A (P x))
    (positive : 0 < LinearMap.det (T.orthogonalProjection.toLinearMap.comp
      (A.toLinearMap.comp T.subtype))) :
    ∃ H : PartialHomeomorph E E, x ∈ H.source ∧ (fun y => f (P y) + y - P y) = H := by
  let N := fun y => f (P y) + y - P y
  let D := fderiv ℝ N x
  have pos : 0 < LinearMap.det D.toLinearMap := normal_jacobian_pos T c x P f face smooth positive
  let B := (LinearMap.equivOfDetNeZero D.toLinearMap pos.ne').toContinuousLinearEquiv
  have der := normal_map_strict T c x P f face smooth
  have derD : HasStrictFDerivAt N D x := by
    dsimp only [D,N]
    rw [der.hasFDerivAt.fderiv]
    exact der
  have derB : HasStrictFDerivAt N B.toContinuousLinearMap x := derD
  exact ⟨derB.toPartialHomeomorph N,derB.mem_toPartialHomeomorph_source,derB.toPartialHomeomorph_coe.symm⟩

end DRSelection.FaceJacobian
