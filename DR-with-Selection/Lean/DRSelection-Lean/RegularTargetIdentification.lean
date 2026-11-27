import ProperLocalUnivalence
import Mathlib.Topology.LocalAtTarget

/-! To identify an interior solution it is enough to count inverse images
over a connected dense set of regular target values. Near the true solution
the map is open. A competing boundary solution can be approached by points
where the same openness holds. -/
open Set Filter Topology Function
namespace DRSelection.Univalence
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- A closed map with local inverses above an open connected target subset
has singleton fibers throughout that subset if it has one there. -/
theorem injOn_regular_preimage (F : X → Y) (C : Set Y) (oc : IsOpen C)
    (conn : IsPreconnected C) (cont : Continuous F) (closedF : IsClosedMap F)
    (reg : IsLocalHomeomorphOn F (F ⁻¹' C))
    (witness : ∃ y ∈ C, ∃! x, F x = y) : InjOn F (F ⁻¹' C) := by
  let X' := F ⁻¹' C
  let f := C.restrictPreimage F
  have oX : IsOpen X' := oc.preimage cont
  have all : IsLocalHomeomorph (F ∘ ((↑) : X' → X)) := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact reg.comp oX.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      (fun x _ => x.property)
  have loc : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp
    (g := ((↑) : C → Y)) all oc.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    ((cont.comp continuous_subtype_val).subtype_mk _)
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp conn
  obtain ⟨y,hy,x,hx,hxy⟩ := witness
  have hi := injective_of_unique_fiber f loc (closedF.restrictPreimage C) (by
    refine ⟨⟨y,hy⟩,⟨x,show F x ∈ C from hx.symm ▸ hy⟩,Subtype.ext hx,?_⟩
    intro z hz; exact Subtype.ext (hxy _ (congrArg Subtype.val hz)))
  exact fun x hx y hy eq => congrArg Subtype.val (@hi ⟨x,hx⟩ ⟨y,hy⟩ (Subtype.ext eq))

/-- If the target map is locally open at x and a competing point is in the
closure of locally open points, equality at an interior solution already
contradicts generic injectivity. -/
theorem unique_against_closure (F : X → Y) (hc : Continuous F) (C : Set Y) (denseC : Dense C)
    (inj : InjOn F (F ⁻¹' C)) (S : Set X) (openAt : ∀ a ∈ S, (𝓝 a).map F = 𝓝 (F a))
    {x z : X} (hx : x ∈ S) (hz : z ∈ closure S) (eq : F z = F x) : z = x := by
  by_contra ne
  obtain ⟨U,V,oU,oV,xU,zV,dis⟩ := t2_separation (Ne.symm ne)
  have imU : F '' U ∈ 𝓝 (F x) := openAt x hx ▸ Filter.image_mem_map (oU.mem_nhds xU)
  obtain ⟨B,subB,oB,fxB⟩ := mem_nhds_iff.mp imU
  have zB : z ∈ V ∩ F ⁻¹' B := ⟨zV,show F z ∈ B by rwa [eq]⟩
  obtain ⟨v,hvB,hvS⟩ := mem_closure_iff.mp hz _ (oV.inter (oB.preimage hc)) zB
  have imV : F '' V ∈ 𝓝 (F v) := openAt v hvS ▸ Filter.image_mem_map (oV.mem_nhds hvB.1)
  obtain ⟨W,subW,oW,fvW⟩ := mem_nhds_iff.mp imV
  obtain ⟨y,hy,hyC⟩ := denseC.inter_open_nonempty _ (oB.inter oW) ⟨F v,hvB.2,fvW⟩
  obtain ⟨a,ha,hae⟩ := subB hy.1
  obtain ⟨b,hb,hbe⟩ := subW hy.2
  exact disjoint_left.mp dis ha (inj (show F a ∈ C by rwa [hae]) (show F b ∈ C by rwa [hbe]) (hae.trans hbe.symm) ▸ hb)

omit [T2Space X] in
/-- A singleton target with a local inverse has a whole neighborhood of
singleton targets when the full map is closed. This lets the witness be
chosen away from the excluded critical values. -/
theorem regular_witness (F : X → Y) (closedF : IsClosedMap F) (C : Set Y) (denseC : Dense C)
    {x : X} (h : ∃ e : PartialHomeomorph X Y, x ∈ e.source ∧ F = e)
    (unique : ∀ z, F z = F x → z = x) : ∃ y ∈ C, ∃! z, F z = y := by
  obtain ⟨e,xe,rfl⟩ := h
  have hc : e x ∈ (e '' e.sourceᶜ)ᶜ := by
    rintro ⟨z,hz,eq⟩
    exact hz (unique z eq ▸ xe)
  have o := e.open_target.inter (closedF _ e.open_source.isClosed_compl).isOpen_compl
  obtain ⟨y,hy,hyC⟩ := denseC.inter_open_nonempty _ o ⟨e x,e.map_source xe,hc⟩
  refine ⟨y,hyC,e.symm y,e.right_inv hy.1,?_⟩
  intro z hz
  have zs : z ∈ e.source := by
    by_contra hn
    exact hy.2 ⟨z,hn,hz⟩
  rw [←hz,e.left_inv zs]

end DRSelection.Univalence
