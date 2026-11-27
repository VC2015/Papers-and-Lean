import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! A segment leaving a fixed point can hit an exceptional set only along
a ray through that set. Choosing an intermediate point outside the two
families of rays gives a path by two segments. This applies to null rays
and, in particular, to affine subspaces of codimension at least two. -/
open Set MeasureTheory Module
noncomputable section
namespace DRSelection.AffineAvoidance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def shadow (bad : Set E) (x : E) : Set E :=
  {z | (segment ℝ x z ∩ bad).Nonempty}

theorem shadow_eq_rays (bad : Set E) {x : E} (hx : x ∉ bad) :
    shadow bad x = {z | ∃ a ∈ bad, ∃ t : ℝ, 1 ≤ t ∧ z = AffineMap.lineMap x a t} := by
  ext z
  constructor
  · rintro ⟨a,has,hb⟩
    rw [segment_eq_image_lineMap] at has
    obtain ⟨t,ht,he⟩ := has
    have hne : t ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at he
      exact hx (he ▸ hb)
    have htpos := lt_of_le_of_ne ht.1 hne.symm
    refine ⟨a,hb,t⁻¹, (one_le_inv₀ htpos).mpr ht.2,?_⟩
    rw [←he]
    simp [AffineMap.lineMap_apply_module',smul_smul,hne]
  · rintro ⟨a,ha,t,ht,rfl⟩
    have hpos := lt_of_lt_of_le zero_lt_one ht
    refine ⟨a,?_,ha⟩
    rw [segment_eq_image_lineMap]
    exact ⟨t⁻¹,⟨(inv_pos.mpr hpos).le,(inv_le_one₀ hpos).mpr ht⟩,by
      simp [AffineMap.lineMap_apply_module',smul_smul,hpos.ne']⟩

theorem shadow_subset_rayUnion (bad : Set E) {x : E} (hx : x ∉ bad) :
    shadow bad x ⊆ {z | ∃ w ∈ bad, ∃ t : ℝ, z = x + t • (w-x)} := by
  rw [shadow_eq_rays _ hx]
  rintro z ⟨w,hw,t,_,rfl⟩
  exact ⟨w,hw,t,by rw [AffineMap.lineMap_apply_module',add_comm]⟩

theorem pathConnected_diff_of_shadows {U bad : Set E} (cv : Convex ℝ U)
    (hne : (U \ bad).Nonempty)
    (avoid : ∀ x ∈ U \ bad, ∀ y ∈ U \ bad, (U \ (shadow bad x ∪ shadow bad y)).Nonempty) :
    IsPathConnected (U \ bad) := by
  refine isPathConnected_iff.mpr ⟨hne,?_⟩
  intro x hx y hy
  obtain ⟨z,hU,hz⟩ := avoid x hx y hy
  have join {w : E} (h : w ∈ U) (a : z ∉ shadow bad w) : JoinedIn (U \ bad) w z := by
    apply JoinedIn.of_segment_subset
    intro u hu
    exact ⟨cv.segment_subset h hU hu,fun hb => a ⟨u,hu,hb⟩⟩
  exact (join hx.1 (fun i => hz (Or.inl i))).trans (join hy.1 (fun i => hz (Or.inr i))).symm

/-- Measurability of the exceptional shadows is unnecessary: zero outer
measure suffices. The measure only needs to give positive mass to the
specified open region (or any other convex region under consideration). -/
theorem pathConnected_diff_of_null_shadows [MeasurableSpace E] (μ : Measure E)
    {U bad : Set E} (cv : Convex ℝ U) (hU : μ U ≠ 0) (null : μ bad = 0)
    (rays : ∀ x ∈ U \ bad, μ (shadow bad x) = 0) : IsPathConnected (U \ bad) := by
  have n {s : Set E} (h : μ s = 0) : (U \ s).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    apply hU
    rw [←measure_diff_null (s:=U) h,he,measure_empty]
  exact pathConnected_diff_of_shadows cv (n null) (fun x hx y hy =>
    n (measure_union_null (rays x hx) (rays y hy)))

variable [FiniteDimensional ℝ E] {ι : Type*} [Countable ι]

noncomputable def regularSet (A : ι → AffineSubspace ℝ E) : Set E := {x | ∀ i, x ∉ A i}

omit [FiniteDimensional ℝ E] in
private theorem dense_compl_affine (A : AffineSubspace ℝ E)
    (h : finrank ℝ A.direction < finrank ℝ E) : Dense (A : Set E)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  have top := isOpen_interior.affineSpan_eq_top ⟨x,hx⟩
  have sub : affineSpan ℝ (interior (A : Set E)) ≤ A := affineSpan_le.mpr interior_subset
  rw [top,top_le_iff] at sub
  rw [sub,AffineSubspace.direction_top,finrank_top] at h
  exact lt_irrefl _ h

theorem dense_regularSet (A : ι → AffineSubspace ℝ E)
    (h : ∀ i, finrank ℝ (A i).direction < finrank ℝ E) : Dense (regularSet A) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have eq : regularSet A = ⋂ i, ((A i : Set E)ᶜ) := by ext x; simp [regularSet]
  rw [eq]
  exact dense_iInter_of_isOpen (fun i => (A i).closed_of_finiteDimensional.isOpen_compl)
    (fun i => dense_compl_affine _ (h i))

theorem dense_in_open (A : ι → AffineSubspace ℝ E)
    (h : ∀ i, finrank ℝ (A i).direction < finrank ℝ E) {U : Set E} (op : IsOpen U) :
    U ⊆ closure (U ∩ regularSet A) := by
  simpa only [inter_comm] using (dense_regularSet A h).open_subset_closure_inter op

private noncomputable def coneSpan (A : AffineSubspace ℝ E) (x : E) :=
  affineSpan ℝ (insert x (A : Set E))

omit [FiniteDimensional ℝ E] in
private theorem shadow_affine_subset (A : AffineSubspace ℝ E) {x : E} (hx : x ∉ A) :
    shadow (A : Set E) x ⊆ coneSpan A x := by
  rw [shadow_eq_rays _ hx]
  rintro z ⟨a,ha,t,_,rfl⟩
  apply AffineMap.lineMap_mem
  · exact subset_affineSpan ℝ _ (mem_insert _ _)
  · exact subset_affineSpan ℝ _ (mem_insert_of_mem _ ha)

theorem pathConnected_open_inter_regularSet (A : ι → AffineSubspace ℝ E)
    (h : ∀ i, finrank ℝ (A i).direction + 2 ≤ finrank ℝ E)
    {U : Set E} (op : IsOpen U) (cv : Convex ℝ U) (hne : U.Nonempty) :
    IsPathConnected (U ∩ regularSet A) := by
  let bad := ⋃ i, (A i : Set E)
  have eq : U ∩ regularSet A = U \ bad := by ext x; simp [regularSet,bad]
  rw [eq]
  apply pathConnected_diff_of_shadows cv
  · rw [←eq]
    exact (dense_regularSet A (fun i => by have := h i; omega)).inter_open_nonempty U op hne
  · intro x hx y hy
    let B (i : ι × Bool) := coneSpan (A i.1) (if i.2 then x else y)
    have small (i) : finrank ℝ (B i).direction < finrank ℝ E := by
      let v := if i.2 then x else y
      let S : Set E := insert v (A i.1 : Set E)
      calc
        finrank ℝ (B i).direction = finrank ℝ (vectorSpan ℝ S) :=
          congrArg (fun m : Submodule ℝ E => finrank ℝ m) (direction_affineSpan ℝ S)
        _ ≤ finrank ℝ (A i.1).direction + 1 := finrank_vectorSpan_insert_le (A i.1) v
        _ < finrank ℝ E := by have hh := h i.1; omega
    obtain ⟨z,hz,havoid⟩ := (dense_regularSet B small).inter_open_nonempty U op hne
    refine ⟨z,hz,?_⟩
    have dodge {v} (hv : v ∉ bad) (safe : ∀ i, z ∉ coneSpan (A i) v) :
        z ∉ shadow bad v := by
      rintro ⟨a,ha,hbad⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hbad
      exact safe i (shadow_affine_subset (A i) (fun j => hv (mem_iUnion.mpr ⟨i,j⟩)) ⟨a,ha,hi⟩)
    exact (not_or.mpr ⟨dodge hx.2 (fun i => by simpa [B] using havoid (i,true)),
      dodge hy.2 (fun i => by simpa [B] using havoid (i,false))⟩)

end DRSelection.AffineAvoidance
