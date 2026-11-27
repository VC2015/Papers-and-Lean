import PolytopeFaceCover
import PolytopeRegularIdentification
import NormalRegularTargets
import FiniteAffineSelection
import FiniteSelectionCharts

/-! The local normal-map calculation and the count of preimages over regular
targets give uniqueness against all competing parameters, including the
boundary of the polytope. -/

open Set Filter Function
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projected derivative has positive determinant on the tangent
space of each nonempty exposed face, at every parameter on that face. -/
noncomputable def PositiveFaces (V : Finset E) (f : E → E) : Prop :=
  ∀ i : Face V, ∀ x ∈ i.hull, 0 < LinearMap.det
    (i.tangent.orthogonalProjection.toLinearMap.comp ((fderiv ℝ f x).toLinearMap.comp i.tangent.subtype))

private theorem chart_of_local_form {V : Finset E} (p : Projection (convexHull ℝ (V : Set E)))
    (f : E → E) (smooth : ∀ u ∈ convexHull ℝ (V : Set E), ContDiffAt ℝ 1 f u)
    (positive : PositiveFaces V f) {x : E}
    (localForm : PolyhedralSelection.LocalForm p.proj (fun i z => i.linear z + i.offset)
      (faceCell p) x) :
    ∃ e : PartialHomeomorph E E, x ∈ e.source ∧ extension p f = e := by
  have df := (smooth _ (p.mem x)).hasStrictFDerivAt (by norm_num)
  have pos (i : Face V) (hx : x ∈ faceCell p i) :
      0 < LinearMap.det (OrientedSeam.normalDerivative (fderiv ℝ f (p.proj x)) i.linear).toLinearMap :=
    faceCell_normal_positive p (fderiv ℝ f) i hx (positive i)
  rcases localForm with ⟨i,hi,h⟩ | ⟨a,b,n,ha,hb,normal,h⟩
  · exact OrientedSeam.affine_selection_cell_chart f p.proj x _ df i.linear i.offset (pos i hi) h
  · exact OrientedSeam.affine_selection_seam_chart f p.proj p.lipschitz x _ df n normal
      a.linear b.linear a.offset b.offset (pos a ha) (pos b hb) h

/-- A finite affine representation of the projection determines its regular
charts. A codimension-two cover of the remaining seams ensures that their
images cannot disconnect the set of regular targets. -/
theorem identifies_from_face_charts {V : Finset E} (p : Projection (convexHull ℝ (V : Set E)))
    (f : E → E) (smooth : ∀ u ∈ convexHull ℝ (V : Set E), ContDiffAt ℝ 1 f u)
    (positive : PositiveFaces V f)
    (bad : Set E) (closed : IsClosed bad) {κ : Type*} [Finite κ] (A : κ → AffineSubspace ℝ E)
    (codim : ∀ i, Module.finrank ℝ (A i).direction+1 < Module.finrank ℝ E)
    (cover : bad ⊆ ⋃ i, (A i : Set E))
    (charts : ∀ x ∉ bad, PolyhedralSelection.LocalForm p.proj
      (fun i z => i.linear z + i.offset) (faceCell p) x)
    {x z : E} (hx : x ∈ interior (convexHull ℝ (V : Set E))) (hz : z ∈ convexHull ℝ (V : Set E))
    (eq : f z = f x) : z = x := by
  have cont : ContinuousOn f (convexHull ℝ (V : Set E)) :=
    fun u hu => (smooth u hu).continuousAt.continuousWithinAt
  obtain ⟨op,den,conn,_,lift⟩ := normal_regular_targets p V.finite_toSet.isCompact_convexHull
    (convex_convexHull ℝ _) f smooth A codim closed cover
  have localReg : IsLocalHomeomorphOn (extension p f) badᶜ := fun i hi =>
    chart_of_local_form p f smooth positive (charts i hi)
  exact identifies_interior_of_regular_targets (V : Set E) V.finite_toSet p f cont
    (regularTargets p f bad) op conn.isConnected.isPreconnected den (lift localReg)
    (fun _ hu => map_nhds_of_full_face p f (fderiv ℝ f)
      (fun t ht => (smooth t ht).hasStrictFDerivAt (by norm_num)) positive hu)
    hx hz eq

end DRSelection.PolytopeNormal
