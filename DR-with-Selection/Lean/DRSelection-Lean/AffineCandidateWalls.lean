import FiniteAffineSelection
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Tactic.Abel

open Set Function
namespace DRSelection.PolyhedralSelection
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {ι : Type*} [Fintype ι]

private theorem wall_for_pair (A B : E →L[ℝ] V) (a b : V) (ne : A ≠ B) :
    ∃ w : Wall E, ∀ z, A z+a=B z+b → z ∈ w.on := by
  classical
  have ex : ∃ v, A v-B v ≠ 0 := by
    apply Classical.byContradiction
    push_neg
    intro h
    exact ne (ContinuousLinearMap.ext fun v => sub_eq_zero.mp (h v))
  obtain ⟨v,hv⟩ := ex
  obtain ⟨d,_,hd⟩ := exists_dual_vector ℝ (A v-B v) hv
  let n := d.comp (A-B)
  have nz : n v ≠ 0 := by
    change d (A v-B v) ≠ 0
    rw [hd]
    exact norm_ne_zero_iff.mpr hv
  refine ⟨⟨n,d (b-a),⟨(n v)⁻¹ • v,?_⟩⟩,?_⟩
  · simp [nz]
  · intro z eq
    change d (A z-B z)=d (b-a)
    congr 1
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using eq)

/-- One separating wall for every pair of distinct linear parts is enough.
Pairs with identical linear parts and distinct offsets never coincide. -/
theorem candidate_walls (A : ι → E →L[ℝ] V) (b : ι → V) :
    ∃ (m : ℕ) (w : Fin m → Wall E), ∀ z i j,
      A i z+b i=A j z+b j → (fun t => A i t+b i) ≠ (fun t => A j t+b j) →
      ∃ t, z ∈ (w t).on := by
  classical
  let I := {ij : ι × ι // A ij.1 ≠ A ij.2}
  let w (i : I) := (wall_for_pair _ _ (b i.val.1) (b i.val.2) i.property).choose
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,fun t => w (e.symm t),fun z i j hz ne => ?_⟩
  have distinct : A i ≠ A j := by
    intro he
    rw [he] at hz
    have be := add_left_cancel hz
    exact ne (by simp [he,be])
  let ij : I := ⟨(i,j),distinct⟩
  refine ⟨e ij,?_⟩
  change z ∈ (w (e.symm (e ij))).on
  rw [e.symm_apply_apply]
  exact (wall_for_pair _ _ _ _ distinct).choose_spec z hz

/-- The walls depend only on the finite list of affine formulas. For every
continuous selection satisfying the closed masks, the exceptional locus
consists of intersections of nonparallel walls from that same list. -/
theorem affine_local_form (P : E → V) (pcont : Continuous P) (A : ι → E →L[ℝ] V) (b : ι → V)
    (mask : ι → Set E) (closed : ∀ i, IsClosed (mask i)) (cover : ∀ z, ∃ i, z ∈ mask i)
    (matchF : ∀ i z, z ∈ mask i → P z = A i z+b i) :
    ∃ (m : ℕ) (w : Fin m → Wall E), ∀ x ∉ exceptional w,
      LocalForm P (fun i z => A i z+b i) mask x := by
  obtain ⟨m,w,hw⟩ := candidate_walls A b
  exact ⟨m,w,fun _ hx => local_form_off_intersections P pcont _ (fun i => (A i).continuous.add continuous_const)
    mask closed cover matchF w hw hx⟩
end DRSelection.PolyhedralSelection
