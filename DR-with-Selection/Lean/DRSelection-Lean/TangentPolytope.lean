import SupportingPolytope

open Set Metric
noncomputable section
namespace DRSelection.Univalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inequality only constrains a unit direction in a supporting
hyperplane. At a smooth boundary point its kernel is the tangent plane. -/
noncomputable def TangentPositiveAt (K : Set E) (Q : E → E → ℝ) (x : E) : Prop :=
  ∀ (l : E →L[ℝ] ℝ) (v : E), ‖l‖ = 1 → ‖v‖ = 1 → l v = 0 →
    (∀ z ∈ K, l z ≤ l x) → 0 < Q x v

/-- Compactness of the unit normals and unit tangent directions prevents
strict boundary positivity from disappearing immediately off the body. -/
theorem tangent_positive_open (K : Set E) (Q : E → E → ℝ)
    (cq : Continuous (fun t : E × E => Q t.1 t.2)) :
    IsOpen {x | TangentPositiveAt K Q x} := by
  let N := sphere (0 : E →L[ℝ] ℝ) 1
  let V := sphere (0 : E) 1
  letI : CompactSpace N := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace V := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let A := E × (N × V)
  let n (a : A) : E →L[ℝ] ℝ := a.2.1.1
  let v (a : A) : E := a.2.2.1
  have cn : Continuous n := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have cv : Continuous v := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  let D : Set A := {a | n a (v a) = 0} ∩ {a | Q a.1 (v a) ≤ 0} ∩
    ⋂ z : K, {a | n a z ≤ n a a.1}
  have closedD : IsClosed D := ((isClosed_eq (cn.clm_apply cv) continuous_const).inter
      (isClosed_le (cq.comp (continuous_fst.prodMk cv)) continuous_const)).inter
    (isClosed_iInter fun z => isClosed_le (cn.clm_apply continuous_const) (cn.clm_apply continuous_fst))
  have ce := isClosedMap_fst_of_compactSpace D closedD
  have eq : {x | TangentPositiveAt K Q x} = (Prod.fst '' D)ᶜ := by
    ext x
    constructor
    · intro h
      rintro ⟨⟨x',l,u⟩,hx,rfl⟩
      exact not_le_of_gt (h l u (mem_sphere_zero_iff_norm.mp l.property) (mem_sphere_zero_iff_norm.mp u.property)
        hx.1.1 (fun z hz => mem_iInter.mp hx.2 (⟨z,hz⟩ : K))) hx.1.2
    · intro h l u nl nu lv sup
      apply lt_of_not_ge
      intro neg
      apply h
      let a : A := (x,⟨l,mem_sphere_zero_iff_norm.mpr nl⟩,⟨u,mem_sphere_zero_iff_norm.mpr nu⟩)
      exact ⟨a,⟨⟨lv,neg⟩,mem_iInter.mpr fun z => sup z z.property⟩,rfl⟩
  exact eq.symm ▸ ce.isOpen_compl

/-- A compact convex set satisfying the strict tangential criterion admits
a polyhedral enlargement inside the desired neighborhood. At every active
wall its tangent directions have strictly positive quadratic form. -/
theorem tangent_positive_polytope {K U : Set E} (Q : E → E → ℝ)
    (cq : Continuous (fun t : E × E => Q t.1 t.2)) (hk : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) (uo : IsOpen U) (ku : K ⊆ U)
    (positive : ∀ x ∈ K, TangentPositiveAt K Q x) :
    ∃ S : Finset (SupportWall K), K ⊆ outerPolytope S ∧ outerPolytope S ⊆ U ∧
      IsCompact (outerPolytope S) ∧ ∀ x ∈ outerPolytope S, ∀ w ∈ S,
      w.normal x = w.normal w.foot → ∀ v : E, ‖v‖ = 1 → w.normal v = 0 → 0 < Q x v := by
  obtain ⟨S,ks,inside,compact⟩ := supporting_polytope_inside hk hne hc
    (uo.inter (tangent_positive_open K Q cq)) (fun x hx => ⟨ku hx,positive x hx⟩)
  refine ⟨S,ks,fun x hx => (inside hx).1,compact,?_⟩
  intro x hx w _ active v nv tangent
  exact (inside hx).2 w.normal v w.unit nv tangent fun z hz => (w.supports z hz).trans_eq active.symm

end DRSelection.Univalence
