import FiniteVertices
import TangentDeterminants
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Set Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.Univalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

private theorem common_strict {C : Set E} (conv : Convex ℝ C) (ne : C.Nonempty)
    (S : Finset (SupportWall K)) (le : ∀ x ∈ C, x ∈ outerPolytope S)
    (strict : ∀ w ∈ S, ∃ x ∈ C, w.normal x < w.normal w.foot) :
    ∃ x ∈ C, ∀ w ∈ S, w.normal x < w.normal w.foot := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨x,hx⟩ := ne; exact ⟨x,hx,by simp⟩
  | @insert w S ws ih =>
    have sub (a : SupportWall K) (ha : a ∈ S) := (show a ∈ insert w S from Finset.mem_insert_of_mem ha)
    obtain ⟨x,hx,old⟩ := ih (fun x hx a ha => le x hx a (sub a ha)) fun a ha => strict a (sub a ha)
    obtain ⟨y,hy,sy⟩ := strict w (Finset.mem_insert_self ..)
    let z := (1/2:ℝ) • x + (1/2:ℝ) • y
    have hz : z ∈ C := conv hx hy (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by norm_num)
    refine ⟨z,hz,?_⟩
    intro a ha
    have eval : a.normal z = (1/2:ℝ)*a.normal x + (1/2:ℝ)*a.normal y := by simp [z]
    rw [eval]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · have wx : a.normal x ≤ a.normal a.foot := le x hx a (Finset.mem_insert_self ..)
      linarith
    · have ay : a.normal y ≤ a.normal a.foot := le y hy a ha
      linarith [old a ha']

/-- Every nonempty proper exposed face of a finite intersection of
halfspaces lies in at least one of its defining walls. This includes
faces of higher codimension. -/
theorem exposed_in_defining_wall (S : Finset (SupportWall K)) (l : E →L[ℝ] ℝ) (b : ℝ)
    (nonzero : l ≠ 0) (bound : ∀ x ∈ outerPolytope S, l x ≤ b)
    (attained : ∃ x ∈ outerPolytope S, l x = b) :
    ∃ w ∈ S, ∀ x ∈ outerPolytope S, l x = b → w.normal x = w.normal w.foot := by
  classical
  let P := outerPolytope S
  let F := P ∩ {x | l x = b}
  have convexP : Convex ℝ P := by
    have eq : P = ⋂ w ∈ S, w.halfspace := by ext; simp [P,outerPolytope]
    rw [eq]; exact convex_iInter fun w => convex_iInter fun _ => convex_halfSpace_le w.normal.toLinearMap.isLinear _
  have conv : Convex ℝ F := convexP.inter (convex_hyperplane l.toLinearMap.isLinear b)
  obtain ⟨a,ap,ae⟩ := attained
  by_contra! bad
  have miss (w) (ws : w ∈ S) : ∃ x ∈ F, w.normal x < w.normal w.foot := by
    obtain ⟨x,xp,lx,wx⟩ := bad w ws
    exact ⟨x,⟨xp,lx⟩,lt_of_le_of_ne (xp w ws) wx⟩
  obtain ⟨z,⟨zp,eq⟩,gap⟩ := common_strict conv ⟨a,ap,ae⟩ S (fun _ hx => hx.1) miss
  obtain ⟨v,nz⟩ : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact nonzero (ContinuousLinearMap.ext fun v => h v)
  obtain ⟨d,positive⟩ : ∃ d, 0 < l d := by
    rcases lt_or_gt_of_ne nz with h | h
    · exact ⟨-v,by simpa using h⟩
    · exact ⟨v,h⟩
  have inP : ∀ᶠ t : ℝ in 𝓝 0, z+t • d ∈ P := by
    have each (w : S) : ∀ᶠ t : ℝ in 𝓝 0, w.1.normal (z+t • d) ≤ w.1.normal w.1.foot := by
      have c : Continuous (fun t : ℝ => w.1.normal (z+t • d)) :=
        w.1.normal.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (c.continuousAt.eventually_lt continuousAt_const
        (by simpa using gap w.1 w.property : w.1.normal (z+(0:ℝ) • d) < w.1.normal w.1.foot)).mono
        fun _ h => h.le
    exact (eventually_all.mpr each).mono fun t ht w hw => ht ⟨w,hw⟩
  obtain ⟨t,ht,tp⟩ := ((inP.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)).exists
  have h := bound _ ht
  change l (z+t • d) ≤ b at h
  change l z = b at eq
  simp only [map_add,map_smul,smul_eq_mul,eq] at h
  linarith [mul_pos tp positive]

theorem face_direction_in_wall (F : Set E) (w : SupportWall K)
    (hw : ∀ x ∈ F, w.normal x = w.normal w.foot) :
    vectorSpan ℝ F ≤ LinearMap.ker w.normal.toLinearMap := by
  rw [vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  change w.normal (a-b) = 0
  rw [map_sub,hw a ha,hw b hb,sub_self]

end DRSelection.Univalence
