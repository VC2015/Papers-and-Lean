import SupportingFaces
import PolytopeFaceCover
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Set Filter
open scoped Topology InnerProductSpace
open DRSelection.PolytopeNormal
noncomputable section
namespace DRSelection.Univalence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem determinant_top_compression (J : E →L[ℝ] E) :
    let T : Submodule ℝ E := ⊤
    (T.orthogonalProjection.comp (J.comp T.subtypeL)).det = J.det := by
  let T : Submodule ℝ E := ⊤
  change LinearMap.det (T.orthogonalProjection.toLinearMap.comp (J.toLinearMap.comp T.subtype)) = _
  rw [←DRSelection.FaceJacobian.det_normal_eq_tangent J.toLinearMap T.subtype T.orthogonalProjection.toLinearMap
    (fun v => T.orthogonalProjection_mem_subspace_eq_self v)]
  have id : T.subtype.comp T.orthogonalProjection.toLinearMap = LinearMap.id := by
    ext x
    exact (Submodule.orthogonalProjection_eq_self_iff (K:=T)).mpr (Submodule.mem_top)
  rw [id,LinearMap.comp_id,add_sub_cancel_right]

/-- The polyhedral face-Jacobian criterion holds on a finite-vertex
enlargement of a full-dimensional body under the strict tangential
criterion. Zero normal gives the full determinant; any nonzero
supporting normal exposes a face contained in an active defining wall. -/
theorem smooth_boundary_face_reduction {K U : Set E} (J : E → E →L[ℝ] E) (cj : Continuous J)
    (hk : IsCompact K) (hint : (interior K).Nonempty) (hc : Convex ℝ K)
    (uo : IsOpen U) (ku : K ⊆ U) (orientation : ∀ x ∈ K, 0 < (J x).det)
    (positive : ∀ x ∈ K, TangentPositiveAt K (fun y v => ⟪v,J y v⟫_ℝ) x) :
    ∃ V : Finset E, K ⊆ convexHull ℝ (V : Set E) ∧ convexHull ℝ (V : Set E) ⊆ U ∧
      ∀ i : Face V, ∀ x ∈ i.hull, 0 <
        (i.tangent.orthogonalProjection.comp ((J x).comp i.tangent.subtypeL)).det := by
  classical
  obtain ⟨S,inc,inside,compact,full,faces⟩ := smooth_to_face_criteria J cj hk
    (hint.mono interior_subset) hc uo ku orientation positive
  obtain ⟨W,fin,eq⟩ := vertex_hull S compact
  let V := fin.toFinset
  have hull : convexHull ℝ (V : Set E) = outerPolytope S := by simpa [V] using eq
  refine ⟨V,hull ▸ inc,hull ▸ inside,?_⟩
  intro i x hx
  obtain ⟨n,b,sup,slice⟩ := i.hull_supporting_plane
  have hxp := (slice ▸ hx : x ∈ convexHull ℝ (V : Set E) ∩ {u | ⟪n,u⟫_ℝ = b})
  by_cases nz : n = 0
  · subst n
    have bz : b = 0 := by simpa using hxp.2.symm
    subst b
    simp only [inner_zero_left,Set.setOf_true,Set.inter_univ] at slice
    have interiorH : (interior (convexHull ℝ (V : Set E))).Nonempty :=
      hint.mono (interior_mono (hull ▸ inc))
    have span : affineSpan ℝ i.hull = ⊤ := by
      rw [slice,affineSpan_convexHull]; exact affineSpan_eq_top_of_nonempty_interior interiorH
    have top : i.tangent = ⊤ := by rw [←i.direction_hull,span,AffineSubspace.direction_top]
    rw [top, determinant_top_compression]
    exact full x (hull ▸ hxp.1)
  · let l : E →L[ℝ] ℝ := innerSL ℝ n
    have ne : l ≠ 0 := by
      intro e
      have atn := DFunLike.congr_fun e n
      change ⟪n,n⟫_ℝ = 0 at atn
      exact (real_inner_self_pos.mpr nz).ne' atn
    obtain ⟨w,ws,wall⟩ := exposed_in_defining_wall S l b ne (hull ▸ sup)
      ⟨x,hull ▸ hxp.1,hxp.2⟩
    have hw (v : E) (hv : v ∈ (i.vertices : Set E)) : w.normal v = w.normal w.foot := by
      have h := subset_convexHull ℝ _ hv
      change v ∈ i.hull at h
      rw [slice] at h
      exact wall _ (hull ▸ h.1) h.2
    exact faces x (hull ▸ hxp.1) w ws (wall x (hull ▸ hxp.1) hxp.2)
      i.tangent (face_direction_in_wall _ w hw)

end DRSelection.Univalence
