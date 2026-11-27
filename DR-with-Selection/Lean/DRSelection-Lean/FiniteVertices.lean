import SupportingPolytope
import Mathlib.Analysis.Convex.KreinMilman

open Set Filter
open scoped Topology
noncomputable section
namespace DRSelection.Univalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- An extreme point is determined by its active walls: otherwise a small
segment in the direction of a second point with the same active walls
stays in every halfspace on both sides of the extreme point. -/
theorem finite_vertices (S : Finset (SupportWall K)) :
    ((outerPolytope S).extremePoints ℝ).Finite := by
  classical
  let P := outerPolytope S
  let active (x : E) : Set S := {w | w.1.normal x = w.1.normal w.1.foot}
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : P.extremePoints ℝ => active x.1)
  rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
  change active x = active y at eq
  have each (w : S) : ∀ᶠ t : ℝ in 𝓝 0,
      w.1.normal (x+t • (y-x)) ≤ w.1.normal w.1.foot := by
    have w0 := hx.1 w.1 w.property
    change w.1.normal x ≤ _ at w0
    by_cases wa : w.1.normal x = w.1.normal w.1.foot
    · have wy : w.1.normal y = w.1.normal w.1.foot := (show w ∈ active y from eq ▸ wa)
      exact .of_forall fun t => by simp [wa,wy]
    · have cont : Continuous (fun t : ℝ => w.1.normal (x + t • (y-x))) :=
        w.1.normal.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have strict : w.1.normal (x+ (0:ℝ) • (y-x)) < w.1.normal w.1.foot := by
        simpa using lt_of_le_of_ne w0 wa
      exact (cont.continuousAt.eventually_lt continuousAt_const strict).mono fun _ h => h.le
  have near : ∀ᶠ t : ℝ in 𝓝 0, x+t • (y-x) ∈ P :=
    (eventually_all.mpr each).mono fun t h w hw => h ⟨w,hw⟩
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have both := near.and (neg.eventually near)
  obtain ⟨t,⟨p,m⟩,pos⟩ := ((both.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  have minus : x - t • (y-x) ∈ P := by simpa only [neg_smul, ←sub_eq_add_neg] using m
  have e := (mem_extremePoints_iff_forall_segment.mp hx).2 _ p _ minus
    (mem_segment_add_sub (𝕜:=ℝ) x (t • (y-x)))
  have small : t • (y-x) = 0 := by
    rcases e with e | e
    · exact add_eq_left.mp e
    · exact sub_eq_self.mp e
  exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp small).resolve_left pos.ne')).symm

/-- For a bounded intersection of finitely many supporting halfspaces,
the vertex and halfspace descriptions give exactly the same set. -/
theorem vertex_hull (S : Finset (SupportWall K)) (compact : IsCompact (outerPolytope S)) :
    ∃ V : Set E, V.Finite ∧ convexHull ℝ V = outerPolytope S := by
  let P := outerPolytope S
  let V := P.extremePoints ℝ
  have finite : V.Finite := finite_vertices S
  have cP : Convex ℝ P := by
    have e : P = ⋂ w ∈ S, w.halfspace := by ext; simp [P,outerPolytope]
    rw [e]
    exact convex_iInter fun w => convex_iInter fun _ => convex_halfSpace_le w.normal.toLinearMap.isLinear _
  have eq := closure_convexHull_extremePoints compact cP
  exact ⟨V,finite,(finite.isCompact_convexHull.isClosed.closure_eq).symm.trans eq⟩

end DRSelection.Univalence
