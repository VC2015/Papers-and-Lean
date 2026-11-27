import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! A compact convex body can be enlarged slightly to a polytope cut out
by finitely many of its own supporting halfspaces. If a continuous
quadratic form is strictly positive along boundary tangent spaces, all
active walls of a sufficiently close polytope inherit this positivity. -/
open Set Metric
noncomputable section
namespace DRSelection.Univalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal is normalized and the halfspace actually touches the body. -/
structure SupportWall (K : Set E) where
  normal : E →L[ℝ] ℝ
  unit : ‖normal‖ = 1
  foot : E
  mem : foot ∈ K
  supports : ∀ x ∈ K, normal x ≤ normal foot

noncomputable def SupportWall.halfspace {K : Set E} (w : SupportWall K) : Set E :=
  {x | w.normal x ≤ w.normal w.foot}

noncomputable def outerPolytope {K : Set E} (S : Finset (SupportWall K)) : Set E :=
  {x | ∀ w ∈ S, x ∈ w.halfspace}

omit [FiniteDimensional ℝ E] in
private theorem supporting_separation {K : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) {x : E} (hx : x ∉ K) :
    ∃ w : SupportWall K, w.normal w.foot < w.normal x := by
  obtain ⟨l,u,hu,ux⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hx
  obtain ⟨a,ha,maximal⟩ := hk.exists_isMaxOn hne l.continuous.continuousOn
  have strict := (hu a ha).trans ux
  have pos : 0 < ‖l‖ := norm_pos_iff.mpr (by rintro rfl; simp at strict)
  let n := ‖l‖⁻¹ • l
  have unit : ‖n‖ = 1 := by
    change ‖(‖l‖⁻¹ : ℝ) • l‖ = 1
    exact (norm_smul_of_nonneg (inv_nonneg.mpr pos.le) l).trans (inv_mul_cancel₀ pos.ne')
  let w : SupportWall K := ⟨n,unit,a,ha,fun z hz => mul_le_mul_of_nonneg_left
    (maximal hz) (inv_nonneg.mpr pos.le)⟩
  exact ⟨w, mul_lt_mul_of_pos_left strict (inv_pos.mpr pos)⟩

/-- A finite collection of supporting walls traps the body in any open
neighborhood. The resulting polytope is compact. -/
theorem supporting_polytope_inside {K U : Set E} (hk : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) (uo : IsOpen U) (ku : K ⊆ U) :
    ∃ S : Finset (SupportWall K), K ⊆ outerPolytope S ∧
      outerPolytope S ⊆ U ∧ IsCompact (outerPolytope S) := by
  classical
  obtain ⟨R,_,kr⟩ := hk.isBounded.subset_closedBall_lt 0 (0:E)
  let T := closedBall (0:E) (R+1) \ (U ∩ ball 0 (R+1))
  have kT : IsCompact T := (isCompact_closedBall _ _).diff (uo.inter isOpen_ball)
  let V := fun w : SupportWall K => {x | w.normal w.foot < w.normal x}
  have co : T ⊆ ⋃ w, V w := by
    intro x hx
    apply mem_iUnion.mpr
    apply supporting_separation hk hne hc
    intro xk
    apply hx.2
    exact ⟨ku xk,mem_ball.mpr ((mem_closedBall.mp (kr xk)).trans_lt (by linarith))⟩
  obtain ⟨S,sc⟩ := kT.elim_finite_subcover V (fun w => isOpen_lt continuous_const w.normal.continuous) co
  let P := outerPolytope S
  have kp : K ⊆ P := fun x hx w _ => w.supports x hx
  have dis {x} (xp : x ∈ P) : x ∉ T := by
    intro xt
    obtain ⟨w,hw⟩ := mem_iUnion.mp (sc xt)
    obtain ⟨ws,b⟩ := mem_iUnion.mp hw
    have h1 : w.normal x ≤ w.normal w.foot := xp w ws
    exact (not_lt_of_ge h1) b
  have convexP : Convex ℝ P := by
    have e : P = ⋂ w ∈ S, w.halfspace := by ext; simp [P,outerPolytope]
    rw [e]
    exact convex_iInter fun w => convex_iInter fun _ => convex_halfSpace_le w.normal.toLinearMap.isLinear _
  have closedP : IsClosed P := by
    have e : P = ⋂ w ∈ S, w.halfspace := by ext; simp [P,outerPolytope]
    rw [e]
    exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le w.normal.continuous continuous_const
  have bound : P ⊆ closedBall (0:E) (R+1) := by
    intro x xp
    by_cases hx : x ∈ closedBall (0:E) (R+1)
    · exact hx
    exfalso
    obtain ⟨a,ak⟩ := hne
    have hi := convexP.isPreconnected.intermediate_value (kp ak) xp (show Continuous (fun y : E => dist y 0) from continuous_id.dist continuous_const).continuousOn
    have ax : dist a 0 ≤ R+1 := (mem_closedBall.mp (kr ak)).trans (by linarith)
    have bx : R+1 ≤ dist x 0 := (lt_of_not_ge (mt mem_closedBall.mpr hx)).le
    obtain ⟨t,ts,eq⟩ := hi (show R+1 ∈ Icc (dist a 0) (dist x 0) from ⟨ax,bx⟩)
    exact dis ts ⟨mem_closedBall.mpr eq.le,fun h => (mem_ball.mp h.2).ne eq⟩
  refine ⟨S,kp,?_,(isCompact_closedBall (0:E) (R+1)).of_isClosed_subset closedP bound⟩
  intro x xp
  apply Classical.byContradiction
  intro xu
  exact dis xp ⟨bound xp,fun h => xu h.1⟩

end DRSelection.Univalence
