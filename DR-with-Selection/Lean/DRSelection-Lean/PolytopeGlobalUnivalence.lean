import PolytopeMomentIdentification
import AffineCandidateWalls
import ExceptionalWalls

/-! A finite-valued instrument gives a vector of moment equations. If a fixed
linear projection of those moments has a positive face Jacobian throughout
the parameter polytope, each interior parameter is identified against every
alternative, including alternatives on the boundary. -/
open Set Filter Function
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polyhedral global clause of Lemma A.4. The hypothesized determinants
are precisely the tangent-space compressions on the faces containing each
parameter. All projection, seam and regular-target conditions are derived. -/
theorem identified_on_polytope (V : Finset E) (f : E → E)
    (smooth : ∀ u ∈ convexHull ℝ (V : Set E), ContDiffAt ℝ 1 f u)
    (positive : PositiveFaces V f) {x z : E}
    (hx : x ∈ interior (convexHull ℝ (V : Set E))) (hz : z ∈ convexHull ℝ (V : Set E))
    (eq : f z = f x) : z = x := by
  classical
  haveI : Fintype (Face V) := Fintype.ofFinite _
  obtain ⟨p⟩ := projection_exists V.finite_toSet.isCompact_convexHull
    (convex_convexHull ℝ (V : Set E)) ⟨z,hz⟩
  obtain ⟨m,w,localForm⟩ := PolyhedralSelection.affine_local_form p.proj p.lipschitz.continuous
    (fun i : Face V => i.linear) Face.offset (faceCell p) (faceCell_closed p) (faceCell_cover p)
    (fun i _ hx => faceCell_formula p i hx)
  exact identifies_from_face_charts p f smooth positive (PolyhedralSelection.exceptional w)
    (PolyhedralSelection.exceptional_closed w) (PolyhedralSelection.crossingSpace w)
    (PolyhedralSelection.crossing_codimension w) (PolyhedralSelection.exceptional_eq_crossings w).le
    localForm hx hz eq

/-- Equality of the observed instrument-cell vector implies equality after
the same fixed linear projection used to check the face determinants. -/
theorem projected_moments_identified {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (V : Finset E) (moments : E → W) (R : W →L[ℝ] E)
    (smooth : ∀ u ∈ convexHull ℝ (V : Set E), ContDiffAt ℝ 1 moments u)
    (positive : PositiveFaces V (fun t => R (moments t))) {x z : E}
    (hx : x ∈ interior (convexHull ℝ (V : Set E))) (hz : z ∈ convexHull ℝ (V : Set E))
    (eq : moments z = moments x) : z = x :=
  identified_on_polytope V _ (fun u hu => R.contDiff.contDiffAt.comp u (smooth u hu)) positive hx hz
    (congrArg R eq)

end DRSelection.PolytopeNormal
