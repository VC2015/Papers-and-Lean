import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open Set Filter Function Metric Topology
namespace DRSelection.PolyhedralSelection

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
variable {ι τ : Type*} [Fintype ι] [Fintype τ]

omit [NormedSpace ℝ E] in
/-- A finite continuous selection has one formula on a connected set
where the distinct formulas never agree. Closed masks keep the label of
a face when its formula passes to a boundary point. -/
private theorem single_formula (P : E → V) (pcont : Continuous P) (F : ι → E → V)
    (fcont : ∀ i, Continuous (F i)) (mask : ι → Set E) (cover : ∀ z, ∃ i, z ∈ mask i)
    (matchF : ∀ i z, z ∈ mask i → P z=F i z) (x : E) (s : Set E)
    (ne : s.Nonempty) (conn : IsPreconnected s)
    (eligible : ∀ z ∈ s, ∀ i, z ∈ mask i → x ∈ mask i)
    (sep : ∀ z ∈ s, ∀ i j, F i z = F j z → F i = F j) :
    ∃ i, x ∈ mask i ∧ EqOn P (F i) s := by
  classical
  obtain ⟨a,ha⟩ := ne
  obtain ⟨i,hi⟩ := cover a
  refine ⟨i,eligible _ ha _ hi,?_⟩
  let W : Set s := {z | P z = F i z}
  have cw : IsClosed W :=
    isClosed_eq (pcont.comp continuous_subtype_val) ((fcont i).comp continuous_subtype_val)
  let bad := {j : ι // F j ≠ F i}
  have cc : IsClosed (⋃ j : bad, {z : s | P z = F j z}) :=
    isClosed_iUnion_of_finite fun j => isClosed_eq (pcont.comp continuous_subtype_val)
      ((fcont j).comp continuous_subtype_val)
  have eq : Wᶜ = ⋃ j : bad, {z : s | P z = F j z} := by
    ext z
    simp only [mem_iUnion,mem_setOf_eq]
    constructor
    · intro hn
      obtain ⟨j,hj⟩ := cover z
      have h := matchF j z hj
      exact ⟨⟨j,fun he => hn (by change P z = F i z; rwa [← he])⟩,h⟩
    · rintro ⟨j,hj⟩ hw
      exact j.property (sep z z.property j i (hj.symm.trans hw))
  haveI : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp conn
  have allW := (show IsClopen W from ⟨cw,isClosed_compl_iff.mp (eq ▸ cc)⟩).eq_univ
    (show W.Nonempty from ⟨⟨a,ha⟩,matchF _ _ hi⟩)
  intro z hz
  exact (show (⟨z,hz⟩ : s) ∈ W from allW.symm ▸ mem_univ _)

structure Wall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : E →L[ℝ] ℝ
  c : ℝ
  normal : ∃ d, n d=1

noncomputable def Wall.on (w : Wall E) : Set E := {z | w.n z=w.c}

theorem Wall.closed (w : Wall E) : IsClosed w.on := isClosed_eq w.n.continuous continuous_const

/-- The exceptional set is the union of intersections of two nonparallel
walls. It contains all possible crossings where a single halfspace chart
could fail to describe the finite selection. -/
noncomputable def exceptional (w : τ → Wall E) : Set E :=
  {x | ∃ a b, x ∈ (w a).on ∧ x ∈ (w b).on ∧ (LinearMap.ker (w a).n.toLinearMap) ≠ (LinearMap.ker (w b).n.toLinearMap)}

private theorem in_half_closure (h : E →L[ℝ] ℝ) {x z v : E} {r : ℝ} (hz : z ∈ ball x r)
    (heq : h z = h x) (hv : 0 < h v) :
    z ∈ closure (ball x r ∩ {y | h x < h y}) := by
  let g : ℝ → E := fun t => z+t • v
  have gt : Tendsto g (𝓝[>] 0) (𝓝 z) := by
    have cg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using (cg.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto gt
  filter_upwards [gt.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin (s:=Ioi 0) (a:=0)] with t ht hp
  refine ⟨ht,?_⟩
  change h x < h (z+t • v)
  simp only [map_add,map_smul,smul_eq_mul,heq]
  exact lt_add_of_pos_right _ (mul_pos hp hv)

/-- The labels on both sides remain eligible at x, so their facewise
Jacobian assumptions are available at precisely this point. -/
noncomputable def LocalForm (P : E → V) (F : ι → E → V) (mask : ι → Set E) (x : E) : Prop :=
  (∃ i, x ∈ mask i ∧ ∀ᶠ z in 𝓝 x, P z=F i z) ∨
  (∃ (a b : ι) (h : E →L[ℝ] ℝ), x ∈ mask a ∧ x ∈ mask b ∧ (∃ v, h v=1) ∧
    ∀ᶠ z in 𝓝 x, (0 ≤ h (z-x) → P z=F a z) ∧ (h (z-x) ≤ 0 → P z=F b z))

theorem local_form_off_intersections (P : E → V) (pcont : Continuous P) (F : ι → E → V)
    (fcont : ∀ i, Continuous (F i)) (mask : ι → Set E) (closed : ∀ i, IsClosed (mask i))
    (cover : ∀ z, ∃ i, z ∈ mask i) (matchF : ∀ i z, z ∈ mask i → P z=F i z)
    (w : τ → Wall E) (walls : ∀ z i j, F i z=F j z → F i≠F j → ∃ t, z ∈ (w t).on)
    {x : E} (regular : x ∉ exceptional w) : LocalForm P F mask x := by
  classical
  have evMask : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ mask i → x ∈ mask i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : x ∈ mask i
    · exact .of_forall fun _ _ => hi
    · exact Filter.Eventually.mono ((closed i).isOpen_compl.mem_nhds hi) fun _ hn hz => (hn hz).elim
  have evWall : ∀ᶠ z in 𝓝 x, ∀ t, z ∈ (w t).on → x ∈ (w t).on := by
    apply Filter.eventually_all.mpr
    intro t
    by_cases ht : x ∈ (w t).on
    · exact .of_forall fun _ _ => ht
    · exact Filter.Eventually.mono ((w t).closed.isOpen_compl.mem_nhds ht) fun _ hn hz => (hn hz).elim
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (evMask.and evWall)
  let B := ball x r
  have bx : x ∈ B := mem_ball_self hr
  have mB : ∀ z ∈ B, ∀ i, z ∈ mask i → x ∈ mask i := fun z hz => (sub hz).1
  by_cases no : ¬ ∃ t, x ∈ (w t).on
  · left
    obtain ⟨i,hi,hall⟩ := single_formula P pcont F fcont mask cover matchF x B ⟨x,bx⟩
      (convex_ball x r).isPreconnected mB (fun z hz i j eq => by
        apply Classical.byContradiction
        intro ne
        obtain ⟨t,ht⟩ := walls z i j eq ne
        exact no ⟨t,(sub hz).2 t ht⟩)
    exact ⟨i,hi,Filter.Eventually.mono (isOpen_ball.mem_nhds bx) fun _ hz => hall hz⟩
  push_neg at no
  obtain ⟨t,ht⟩ := no
  let h := (w t).n
  obtain ⟨v,hv⟩ := (w t).normal
  have away (z : E) (hz : z ∈ B) (off : h z ≠ h x) (i j : ι) (eq : F i z=F j z) :
      F i=F j := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨s,hs⟩ := walls z i j eq ne
    have hsx := (sub hz).2 s hs
    have eqker : (LinearMap.ker (w s).n.toLinearMap) = (LinearMap.ker (w t).n.toLinearMap) := by
      apply Classical.byContradiction
      intro dd
      exact regular ⟨s,t,hsx,ht,dd⟩
    have zero : z-x ∈ (LinearMap.ker (w s).n.toLinearMap) := by
      change (w s).n (z-x)=0
      rw [map_sub, show (w s).n z=(w s).c from hs,show (w s).n x=(w s).c from hsx,sub_self]
    rw [eqker] at zero
    exact off (sub_eq_zero.mp (by simpa [h] using zero))
  have side (q : E →L[ℝ] ℝ) (k : E) (hk : 0 < q k)
      (out : ∀ z, q x < q z → h z ≠ h x) :
      ∃ i, x ∈ mask i ∧ ∀ z ∈ B, q x ≤ q z → P z=F i z := by
    let S := B ∩ {z | q x < q z}
    have xs : x ∈ closure S := in_half_closure q bx rfl hk
    have ne : S.Nonempty := by
      apply Classical.byContradiction
      intro hs
      simp [not_nonempty_iff_eq_empty.mp hs] at xs
    have conn : IsPreconnected S :=
      ((convex_ball x r).inter (convex_halfSpace_gt q.toLinearMap.isLinear (q x))).isPreconnected
    obtain ⟨i,hi,hall⟩ := single_formula P pcont F fcont mask cover matchF x S ne conn
      (fun z hz => mB z hz.1) (fun z hz => away z hz.1 (out z hz.2))
    refine ⟨i,hi,fun z hz hq => ?_⟩
    rcases hq.eq_or_lt with eq|lt
    · exact ((isClosed_eq pcont (fcont i)).closure_subset_iff.mpr hall)
        (in_half_closure q hz eq.symm hk)
    · exact hall ⟨hz,lt⟩
  obtain ⟨a,ha,hA⟩ := side h v (hv ▸ zero_lt_one) (fun _ hg => hg.ne')
  obtain ⟨b,hb,hB⟩ := side (-h) (-v) (by simp [h] at hv ⊢; linarith) (fun z hg => by
    simp only [ContinuousLinearMap.neg_apply,neg_lt_neg_iff] at hg
    exact hg.ne)
  right
  refine ⟨a,b,h,ha,hb,⟨v,hv⟩,Filter.Eventually.mono (isOpen_ball.mem_nhds bx) fun z hz => ⟨?_,?_⟩⟩
  · intro hp
    exact hA z hz (sub_nonneg.mp (by simpa only [map_sub] using hp))
  · intro hm
    apply hB z hz
    simpa only [ContinuousLinearMap.neg_apply,neg_le_neg_iff] using (sub_nonpos.mp (by simpa only [map_sub] using hm))

end DRSelection.PolyhedralSelection
