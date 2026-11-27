import NormalFaceGeometry
import TangentialJacobian

/-! Each closed cell of the normal manifold retains a specific exposed
face of the polytope. Its index identifies both the affine projection used
on the cell and the face determinant required at any incident point. -/
open Set Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vertices on a supporting hyperplane. The zero normal includes the
whole polytope among its faces. -/
noncomputable def Exposes (V U : Finset E) : Prop :=
  ∃ (n : E) (b : ℝ), (∀ v ∈ V, ⟪n,v⟫_ℝ ≤ b) ∧
    ∀ v, v ∈ U ↔ v ∈ V ∧ ⟪n,v⟫_ℝ = b

/-- The nonempty exposed faces indexed by the vertices on them. -/
noncomputable def Face (V : Finset E) := {U : ↥V.powerset // U.val.Nonempty ∧ Exposes V U.val}

noncomputable instance (V : Finset E) : Finite (Face V) := by unfold Face; infer_instance

variable {V : Finset E}

noncomputable def Face.vertices (i : Face V) : Finset E := i.val.val
noncomputable def Face.hull (i : Face V) := convexHull ℝ (i.vertices : Set E)
noncomputable def Face.tangent (i : Face V) := vectorSpan ℝ (i.vertices : Set E)

theorem Face.hull_supporting_plane (i : Face V) :
    ∃ (n : E) (b : ℝ), (∀ x ∈ convexHull ℝ (V : Set E), ⟪n,x⟫_ℝ ≤ b) ∧
      i.hull = convexHull ℝ (V : Set E) ∩ {x | ⟪n,x⟫_ℝ = b} := by
  obtain ⟨n,b,le,eq⟩ := i.property.2
  let l : E →ₗ[ℝ] ℝ := innerₛₗ ℝ n
  have upper : convexHull ℝ (V : Set E) ⊆ {x | l x ≤ b} :=
    convexHull_min le (convex_halfSpace_le l.isLinear b)
  refine ⟨n,b,upper,?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨convexHull_mono (fun v hv => ((eq v).mp hv).1) hx,?_⟩
    exact convexHull_min (t := {v | l v = b}) (fun v hv => ((eq v).mp hv).2)
      (convex_hyperplane l.isLinear b) hx
  · rintro ⟨hx,heq⟩
    obtain ⟨S,sV,xS,supp⟩ := finite_support V hx
    exact convexHull_mono (fun v hv => (eq v).mpr ⟨sV hv,supp n b le heq v hv⟩) xS

theorem Face.direction_hull (i : Face V) : (affineSpan ℝ i.hull).direction = i.tangent := by
  have eq : affineSpan ℝ i.hull = affineSpan ℝ (i.vertices : Set E) := by
    apply le_antisymm (affineSpan_le.mpr (convexHull_subset_affineSpan _))
    exact affineSpan_mono ℝ (subset_convexHull _ _)
  rw [eq,direction_affineSpan]
  rfl

variable (p : Projection (convexHull ℝ (V : Set E)))

/-- The orthogonal projection of a point lies on the specified face and its
displacement is normal to that face. These closed sets cover the whole space. -/
noncomputable def faceCell (i : Face V) := {x | p.proj x ∈ i.hull ∧ x-p.proj x ∈ i.tangentᗮ}

theorem faceCell_closed (i : Face V) : IsClosed (faceCell p i) := by
  have h1 := i.vertices.finite_toSet.isCompact_convexHull.isClosed.preimage p.lipschitz.continuous
  have h2 := i.tangent.isClosed_orthogonal.preimage (continuous_id.sub p.lipschitz.continuous)
  exact h1.inter h2

theorem faceCell_cover (x : E) : ∃ i : Face V, x ∈ faceCell p i := by
  let U := exposed V p x
  have nonempty : U.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    have hx := mem_hull_exposed V p x
    change p.proj x ∈ convexHull ℝ (U : Set E) at hx
    rw [h,Finset.coe_empty,convexHull_empty] at hx
    exact hx
  have sub : U ⊆ V := fun v hv => ((mem_exposed V p).mp hv).1
  let i : Face V := ⟨⟨U,Finset.mem_powerset.mpr sub⟩,nonempty, x-p.proj x,_, normal_upper V p x,
    fun _ => mem_exposed V p⟩
  exact ⟨i,mem_hull_exposed V p x,exposed_orthogonal V p x⟩

variable [FiniteDimensional ℝ E]

noncomputable def Face.linear (i : Face V) : E →L[ℝ] E := FaceJacobian.ambientProjection i.tangent

noncomputable def Face.offset (i : Face V) : E :=
  let a := i.property.1.choose
  a - i.linear a

theorem faceCell_formula (i : Face V) {x : E} (hx : x ∈ faceCell p i) :
    p.proj x = i.linear x + i.offset := by
  let a := i.property.1.choose
  have ha : a ∈ i.vertices := i.property.1.choose_spec
  have pin : p.proj x ∈ affineSpan ℝ (i.vertices : Set E) := convexHull_subset_affineSpan _ hx.1
  have ain : a ∈ affineSpan ℝ (i.vertices : Set E) := subset_affineSpan ℝ _ ha
  have tang : p.proj x-a ∈ i.tangent := by
    have h := AffineSubspace.vsub_mem_direction pin ain
    simpa only [direction_affineSpan,vsub_eq_sub] using h
  have horth : (x-a)-(p.proj x-a) ∈ i.tangentᗮ := by
    rw [show (x-a)-(p.proj x-a) = x-p.proj x by abel]
    exact hx.2
  have calcproj : i.linear (x-a) = p.proj x - a :=
    Submodule.eq_orthogonalProjection_of_mem_orthogonal tang horth
  rw [map_sub] at calcproj
  change p.proj x = i.linear x + (a-i.linear a)
  rw [show p.proj x = (p.proj x-a)+a by abel,← calcproj]
  abel

/-- A face determinant at the actual parameter value controls the
corresponding affine piece of the linearized normal map, even at a point
that belongs to several face cells. -/
theorem faceCell_normal_positive (J : E → E →L[ℝ] E) (i : Face V) {x : E}
    (hx : x ∈ faceCell p i)
    (positive : ∀ u ∈ i.hull,
      0 < LinearMap.det (i.tangent.orthogonalProjection.toLinearMap.comp
        ((J u).toLinearMap.comp i.tangent.subtype))) :
    0 < LinearMap.det (((J (p.proj x)).comp i.linear + ContinuousLinearMap.id ℝ E - i.linear).toLinearMap) := by
  change 0 < LinearMap.det ((J (p.proj x)).toLinearMap.comp
    (i.tangent.subtype.comp i.tangent.orthogonalProjection.toLinearMap) + LinearMap.id -
       i.tangent.subtype.comp i.tangent.orthogonalProjection.toLinearMap)
  rw [FaceJacobian.det_normal_eq_tangent _ _ _ (fun a : i.tangent =>
    i.tangent.orthogonalProjection_mem_subspace_eq_self a)]
  exact positive _ hx.1

end DRSelection.PolytopeNormal

namespace DRSelection.PolytopeNormal
open Set Filter
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Finset E}

private noncomputable def wholeFace (V : Finset E) (ne : V.Nonempty) : Face V :=
  ⟨⟨V,Finset.mem_powerset.mpr fun _ hv => hv⟩,ne, 0, 0, by simp, by simp⟩

/-- At an interior parameter, the full-face formula agrees locally with the
identity. Its normal Jacobian is therefore the ordinary moment Jacobian. -/
theorem map_nhds_of_full_face (p : Projection (convexHull ℝ (V : Set E))) (f : E → E)
    (J : E → E →L[ℝ] E)
    (der : ∀ u ∈ convexHull ℝ (V : Set E), HasStrictFDerivAt f (J u) u)
    (positive : ∀ i : Face V, ∀ u ∈ i.hull, 0 < LinearMap.det
      (i.tangent.orthogonalProjection.toLinearMap.comp ((J u).toLinearMap.comp i.tangent.subtype)))
    {x : E} (inside : x ∈ interior (convexHull ℝ (V : Set E))) : (𝓝 x).map f = 𝓝 (f x) := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have xK := interior_subset inside
  have vne : V.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    simp only [h,Finset.coe_empty,convexHull_empty,mem_empty_iff_false] at xK
  let i := wholeFace V vne
  have mask (u : E) (hu : u ∈ convexHull ℝ (V : Set E)) : u ∈ faceCell p i := by
    change p.proj u ∈ convexHull ℝ (V : Set E) ∧ u-p.proj u ∈ i.tangentᗮ
    simp [p.fixes hu,hu]
  have near : (fun z => i.linear z + i.offset) =ᶠ[𝓝 x] id := by
    filter_upwards [mem_interior_iff_mem_nhds.mp inside] with z hz
    change i.linear z + i.offset = z
    rw [← faceCell_formula p i (mask z hz),p.fixes hz]
  have A : i.linear = ContinuousLinearMap.id ℝ E :=
    ((i.linear.hasFDerivAt.add_const i.offset).congr_of_eventuallyEq near.symm).unique (hasFDerivAt_id x)
  have pos := faceCell_normal_positive p J i (mask x xK) (positive i)
  rw [p.fixes xK,A,ContinuousLinearMap.comp_id,add_sub_cancel_right] at pos
  let e := (LinearMap.equivOfDetNeZero (J x).toLinearMap pos.ne').toContinuousLinearEquiv
  have hd : HasStrictFDerivAt f (e : E →L[ℝ] E) x := der x xK
  exact hd.map_nhds_eq_of_equiv

end DRSelection.PolytopeNormal
