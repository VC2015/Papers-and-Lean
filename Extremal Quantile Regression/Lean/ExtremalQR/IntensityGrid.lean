import ExtremalQR.MarkedWindowLimit
import Mathlib.Order.Interval.Set.Union

/-! In the intensity coordinate the response interval of a finite window
can be rescaled to ((0,1]). Subdividing it into equal intervals keeps all
marks in their original cells. The resulting grid meets the small-cell
condition used to obtain the joint count law. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal Function
namespace ExtremalQR.PointProcess

theorem admissible_unions {E I : Type*} {S : Set (Set E)} (empty : ∅ ∈ S)
    (union : ∀ A ∈ S, ∀ B ∈ S, A ∪ B ∈ S)
    (C : I → Set E) (hc : ∀ i, C i ∈ S) (s : Finset I) : (⋃ i ∈ s, C i) ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | insert i s _ ih => simpa using union _ (hc i) _ ih

/-- A bounded intensity per unit response time suffices for the refinement
condition. The sets may carry arbitrary marks, and zero-intensity cells are
allowed. Only intersections with response intervals and finite unions have
to belong to the admissible class. -/
theorem intensity_grid {E : Type*} [MeasurableSpace E] {k : ℕ} (ν : Measure E)
    [IsFiniteMeasure ν] (r : ℝ≥0) (time : E → ℝ) (B : Fin k → Set E)
    (disjoint : Pairwise (Disjoint on B)) (window : ∀ j, B j ⊆ time ⁻¹' Ioc 0 1)
    (L : ℝ) (density : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (r:ℝ)*ν.real (time ⁻¹' Ioc a b) ≤ L*(b-a))
    (S : Set (Set E)) (empty : ∅ ∈ S) (union : ∀ A ∈ S, ∀ C ∈ S, A ∪ C ∈ S)
    (slices : ∀ j a b, B j ∩ (time ⁻¹' Ioc a b) ∈ S) :
    ∀ δ > 0, ∃ G : WindowPartition B S, ∑ i, ((r:ℝ)*ν.real (G.cell i))^2 < δ := by
  classical
  intro δ hδ
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)*L^2/δ)
  let N := n+1
  have hN : 0 < (N:ℝ) := by dsimp [N]; positivity
  have enough : (k:ℝ)*L^2/δ < (N:ℝ) := hn.trans (by simp [N])
  let a := fun i : ℕ => (i:ℝ)/(N:ℝ)
  have mono : StrictMono a := fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) hN
  have a0 : a 0 = 0 := by simp [a]
  have aN : a N = 1 := div_self hN.ne'
  let code : Fin k × Fin N ≃ Fin (k*N) := finProdFinEquiv
  let cell := fun b : Fin (k*N) => B (code.symm b).1 ∩
    time ⁻¹' Ioc (a (code.symm b).2) (a ((code.symm b).2.val+1))
  let group := fun j : Fin k => Finset.univ.filter (fun b : Fin (k*N) => (code.symm b).1 = j)
  have hd : Pairwise (Disjoint on cell) := by
    intro b c hbc
    apply Set.disjoint_left.mpr
    intro x hb hc
    by_cases h : (code.symm b).1 = (code.symm c).1
    · have ht : (code.symm b).2 ≠ (code.symm c).2 := by
        intro eq
        exact hbc (code.symm.injective (Prod.ext h eq))
      have hb' := hb.2
      have hc' := hc.2
      change time x ∈ Ioc _ _ at hb' hc'
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hle := mono.monotone (Nat.succ_le_of_lt hlt)
        exact (not_lt_of_ge (hb'.2.trans hle)) hc'.1
      · have hle := mono.monotone (Nat.succ_le_of_lt hgt)
        exact (not_lt_of_ge (hc'.2.trans hle)) hb'.1
    · exact Set.disjoint_left.mp (disjoint h) hb.1 hc.1
  have covers (j : Fin k) : B j = ⋃ i ∈ group j, cell i := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      have ht : time x ∈ Ioc (a 0) (a N) := by simpa only [a0,aN] using window j hx
      have h := Ioc_subset_biUnion_Ioc N a ht
      simp only [Set.mem_iUnion, Finset.mem_range] at h
      obtain ⟨i,hi,hit⟩ := h
      let v : Fin k × Fin N := (j, ⟨i,hi⟩)
      exact ⟨code v, by simp [group,v], by simpa [cell,v] using And.intro hx hit⟩
    · rintro ⟨i,hi,hx⟩
      have eq : (code.symm i).1 = j := (Finset.mem_filter.mp hi).2
      simpa only [← eq] using hx.1
  let G : WindowPartition B S := {
    size := k*N
    cell := cell
    group := group
    disjoint := hd
    covers := covers
    admissible := admissible_unions empty union cell (fun i => slices _ _ _)
  }
  refine ⟨G, ?_⟩
  have mass (i : Fin (k*N)) : (r:ℝ)*ν.real (cell i) ≤ L/(N:ℝ) := by
    let t := (code.symm i).2
    have ha : 0 ≤ a t := a0 ▸ mono.monotone (Nat.zero_le _)
    have hb : a (t.val+1) ≤ 1 := aN ▸ mono.monotone t.isLt
    have hi := density _ _ ha (mono.monotone (Nat.le_succ _)) hb
    calc
      _ ≤ (r:ℝ)*ν.real (time ⁻¹' Ioc (a t) (a (t.val+1))) :=
        mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) r.coe_nonneg
      _ ≤ _ := hi.trans_eq (by simp [a, add_div]; ring)
  calc
    ∑ i, ((r:ℝ)*ν.real (G.cell i))^2 ≤ ∑ _i : Fin (k*N), (L/(N:ℝ))^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (mul_nonneg r.coe_nonneg measureReal_nonneg) (mass i) 2
    _ = (k:ℝ)*L^2/(N:ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp
      ring
    _ < δ := (div_lt_iff₀ hN).mpr (by linarith only [(div_lt_iff₀ hδ).mp enough])

end ExtremalQR.PointProcess
