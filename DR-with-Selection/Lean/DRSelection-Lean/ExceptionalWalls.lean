import FiniteAffineSelection
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! In a finite hyperplane arrangement, a point that lies on two walls
with different normals belongs to an affine subspace of codimension at
least two. This identifies the entire exceptional set, including
arrangements with repeated, parallel, or disjoint walls. -/
open Set Module
noncomputable section
namespace DRSelection.PolyhedralSelection
variable {E τ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def Wall.affine (w : Wall E) : AffineSubspace ℝ E where
  carrier := w.on
  smul_vsub_vadd_mem t a b c ha hb hc := by
    change w.n (t • (a-b)+c) = w.c
    change w.n a = w.c at ha
    change w.n b = w.c at hb
    change w.n c = w.c at hc
    simp [map_add,map_smul,map_sub,ha,hb,hc]

theorem Wall.direction_eq_ker (w : Wall E) :
    w.affine.direction = LinearMap.ker w.n.toLinearMap := by
  obtain ⟨v,hv⟩ := w.normal
  have mem : w.c • v ∈ w.affine := by change w.n (w.c • v)=w.c; simp [hv]
  ext u
  rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨_,mem⟩]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    change w.n (x-y)=0
    change w.n x = w.c at hx
    change w.n y = w.c at hy
    rw [map_sub,hx,hy,sub_self]
  · intro hu
    change w.n u = 0 at hu
    refine ⟨u+w.c • v,?_,w.c • v,mem,?_⟩
    · change w.n (u+w.c • v)=w.c
      simp [map_add,map_smul,hu,hv]
    · change u = u+w.c • v - w.c • v
      abel

variable [FiniteDimensional ℝ E]

private theorem wall_codim (w : Wall E) :
    finrank ℝ (LinearMap.ker w.n.toLinearMap) + 1 = finrank ℝ E := by
  obtain ⟨v,hv⟩ := w.normal
  have sur : Function.Surjective w.n.toLinearMap := by
    intro r; exact ⟨r • v,by change w.n (r • v) = r; simp [hv]⟩
  have h := LinearMap.finrank_range_add_finrank_ker w.n.toLinearMap
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self] at h
  omega

theorem pair_codimension (v w : Wall E)
    (ne : LinearMap.ker v.n.toLinearMap ≠ LinearMap.ker w.n.toLinearMap) :
    finrank ℝ (v.affine ⊓ w.affine).direction + 1 < finrank ℝ E := by
  have dv := wall_codim v
  have dw := wall_codim w
  have ne_le : ¬ LinearMap.ker v.n.toLinearMap ≤ LinearMap.ker w.n.toLinearMap := fun h =>
    ne (Submodule.eq_of_le_of_finrank_eq h (by omega))
  have proper : LinearMap.ker v.n.toLinearMap ⊓ LinearMap.ker w.n.toLinearMap <
      LinearMap.ker v.n.toLinearMap :=
    lt_of_le_of_ne inf_le_left (fun eq => ne_le (eq ▸ (inf_le_right : _ ⊓ _ ≤ LinearMap.ker w.n.toLinearMap)))
  have dim := Submodule.finrank_lt_finrank_of_lt proper
  have le := AffineSubspace.direction_inf v.affine w.affine
  rw [Wall.direction_eq_ker,Wall.direction_eq_ker] at le
  have below := Submodule.finrank_mono le
  omega

/-- Each index labels two distinct kernel hyperplanes; no pair of
parallel walls enters the union. -/
noncomputable abbrev Crossing (w : τ → Wall E) :=
  {p : τ × τ // LinearMap.ker (w p.1).n.toLinearMap ≠ LinearMap.ker (w p.2).n.toLinearMap}

noncomputable def crossingSpace (w : τ → Wall E) (p : Crossing w) : AffineSubspace ℝ E :=
  (w p.val.1).affine ⊓ (w p.val.2).affine

theorem crossing_codimension (w : τ → Wall E) (p : Crossing w) :
    finrank ℝ (crossingSpace w p).direction + 1 < finrank ℝ E :=
  pair_codimension _ _ p.property

variable [Fintype τ]

omit [FiniteDimensional ℝ E] [Fintype τ] in
theorem exceptional_eq_crossings (w : τ → Wall E) :
    exceptional w = ⋃ p : Crossing w, (crossingSpace w p : Set E) := by
  ext x
  constructor
  · rintro ⟨i,j,hi,hj,hne⟩
    exact mem_iUnion.mpr ⟨⟨(i,j),hne⟩,hi,hj⟩
  · intro h
    obtain ⟨p,hp⟩ := mem_iUnion.mp h
    exact ⟨p.val.1,p.val.2,hp.1,hp.2,p.property⟩

omit [FiniteDimensional ℝ E] in
theorem exceptional_closed (w : τ → Wall E) : IsClosed (exceptional w) := by
  classical
  rw [exceptional_eq_crossings]
  exact isClosed_iUnion_of_finite fun p => (w p.val.1).closed.inter (w p.val.2).closed

end DRSelection.PolyhedralSelection
