import ExtremalQR.RegressionArgminLaw

/-! Identification of the criterion in (9.28) with the objective in
(4.9) up to its common finite random cutoff. The supremum representation
also covers infinite boundary and exterior values. -/
open Filter Set
open scoped Topology
namespace ExtremalQR.Extreme
noncomputable section

theorem shifted_partial_sup {ι : Type*} (f : ι → ℝ) (B : ℝ) :
    (⨆ i, (f i : EReal)) - B = ⨆ i, ((f i - B : ℝ) : EReal) := by
  have move {a c : EReal} : a - B ≤ c ↔ a ≤ c + B :=
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))
  apply le_antisymm
  · apply move.mpr
    apply iSup_le
    intro i
    apply move.mp
    rw [← EReal.coe_sub]
    exact le_iSup (fun i => ((f i-B : ℝ) : EReal)) i
  · apply iSup_le
    intro i
    rw [EReal.coe_sub]
    apply move.mpr
    rw [EReal.sub_add_cancel]
    exact le_iSup (fun j => (f j : EReal)) i

theorem cutoff_criterion_value {E : Type*} (m : E → ℝ) (x : ℕ → E → ℝ)
    (J : ℕ → ℝ) (k δ : ℝ) (z : E)
    (active : ∀ᶠ i in atTop, x i z ≤ J i) (cut : ∀ᶠ i in atTop, -δ ≤ J i) :
    Tightness.criterion m x J k z - ((∑' i, hinge (J i) (-δ) : ℝ) : EReal) =
      ((-k*m z + ∑' i, cutHinge δ (J i) (x i z) : ℝ) : EReal) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (active.and cut)
  let s := Finset.range N
  have off (i) (hi : i ∉ s) : hinge (J i) (x i z) = 0 ∧ hinge (J i) (-δ) = 0 := by
    have h := hN i (by simpa [s] using hi)
    exact ⟨max_eq_right (sub_nonpos.mpr h.1),max_eq_right (sub_nonpos.mpr h.2)⟩
  have eq : Tightness.criterion m x J k z = (Tightness.partialCriterion m x J k s z : EReal) := by
    apply le_antisymm _ (le_iSup _ s)
    apply iSup_le
    intro t
    apply EReal.coe_le_coe_iff.mpr
    apply add_le_add_left
    change ∑ i ∈ t, hinge (J i) (x i z) ≤ ∑ i ∈ s, hinge (J i) (x i z)
    apply (Finset.sum_le_sum_of_subset_of_nonneg (show t ⊆ t ∪ s from Finset.subset_union_left)
      (fun i _ _ => le_max_right (x i z-J i) 0)).trans
    exact (Finset.sum_subset Finset.subset_union_right (fun i _ hi => (off i hi).1)).symm.le
  rw [eq,← EReal.coe_sub,tsum_eq_sum (s := s) (fun i hi => (off i hi).2),
    tsum_eq_sum (s := s) (fun i hi => show cutHinge δ (J i) (x i z) = 0 by simp [cutHinge,(off i hi).1,(off i hi).2])]
  simp only [Tightness.partialCriterion, cutHinge,hinge,Finset.sum_sub_distrib]
  congr 1
  ring

theorem partial_criterion_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : E →ₗ[ℝ] ℝ) (X : ℕ → E →ₗ[ℝ] ℝ) (J : ℕ → ℝ) (k B : ℝ) (s : Finset ℕ) :
    ConvexOn ℝ univ (fun z => Tightness.partialCriterion m (fun i => X i) J k s z - B) := by
  classical
  have linear : ConvexOn ℝ univ (fun z => -k*m z) := ((-k) • m).convexOn (s := univ) convex_univ
  have cv : ConvexOn ℝ univ (fun z => Tightness.partialCriterion m (fun i => X i) J k s z) := by
    induction s using Finset.induction_on with
    | empty => simpa [Tightness.partialCriterion] using linear
    | insert j s hj ih =>
      have h := ih.add ((((X j).convexOn (s := univ) convex_univ).add_const (-J j)).sup
        (convexOn_const (0:ℝ) convex_univ))
      change ConvexOn ℝ univ (fun z => Tightness.partialCriterion m (fun i => X i) J k s z + max ((X j) z + (-J j)) 0) at h
      simpa [Tightness.partialCriterion,Pi.sup_apply,sub_eq_add_neg,Finset.sum_insert hj,
        add_assoc,add_left_comm,add_comm] using h
  simpa [sub_eq_add_neg] using cv.add_const (-B)

end
end ExtremalQR.Extreme
