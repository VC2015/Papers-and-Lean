import RankEntropy
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Measure.Count

/-! # Pointwise rank brackets on finite observation sets

Within a probability bin, the smallest and largest realizable lower
sets form a bracket. We order these sets by their cardinalities, which
preserves inclusion even when several selected observations have the
same outcome or zero sampling weight. -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace DRSelection.FCLT.Brackets

variable {W : Type*} [MeasurableSpace W]

omit [MeasurableSpace W] in
private theorem lower_subset_of_card [Finite W] {D : Set W} {Y : W → ℝ} {s t : ℝ}
    (h : (lowerSet D Y s).ncard ≤ (lowerSet D Y t).ncard) :
    lowerSet D Y s ⊆ lowerSet D Y t := by
  rcases le_total s t with st | ts
  · exact fun _ hw => ⟨hw.1,hw.2.trans st⟩
  · have rev : lowerSet D Y t ⊆ lowerSet D Y s := fun _ hw => ⟨hw.1,hw.2.trans ts⟩
    exact (Set.eq_of_subset_of_ncard_le rev h).ge

/-- A finite probability space admits genuine pointwise threshold brackets
of mass width at most 1/k, with k+1 brackets, regardless of ties or unequal
observation weights. -/
theorem finite_rank_brackets [Finite W] [MeasurableSingletonClass W]
    (Q : Measure W) [IsProbabilityMeasure Q] (D : Set W) (Y : W → ℝ)
    (k : ℕ) (hk : 0 < k) :
    ∃ L U : Fin (k+1) → Set W,
      (∀ j, L j ⊆ U j ∧ Q.real (U j \ L j) ≤ 1/k) ∧
      ∀ y, ∃ j, L j ⊆ lowerSet D Y y ∧ lowerSet D Y y ⊆ U j := by
  classical
  let bin (j : Fin (k+1)) := {y : ℝ | (j.val:ℝ)/k ≤ rank Q D Y y ∧
    rank Q D Y y ≤ j.val/k + 1/k}
  have cover (y : ℝ) : ∃ j, y ∈ bin j := by
    have hy : rank Q D Y y ∈ Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg,by simpa [rank] using (measureReal_mono (μ:=Q) (subset_univ (lowerSet D Y y)))⟩
    obtain ⟨j,lo,hi⟩ := unit_mesh k hk hy
    exact ⟨j,lo,(le_min_iff.mp hi).2⟩
  have bracket (j : Fin (k+1)) : ∃ l u : Set W,
      (l ⊆ u ∧ Q.real (u \ l) ≤ 1/k) ∧
        ∀ y ∈ bin j, l ⊆ lowerSet D Y y ∧ lowerSet D Y y ⊆ u := by
    let R := lowerSet D Y '' bin j
    by_cases occupied : R.Nonempty
    · obtain ⟨l,⟨yl,hl,rfl⟩,lo⟩ := Set.exists_min_image R Set.ncard (Set.toFinite _) occupied
      obtain ⟨u,⟨yu,hu,rfl⟩,hi⟩ := Set.exists_max_image R Set.ncard (Set.toFinite _) occupied
      have all (y : ℝ) (hy : y ∈ bin j) :
          lowerSet D Y yl ⊆ lowerSet D Y y ∧ lowerSet D Y y ⊆ lowerSet D Y yu :=
        ⟨lower_subset_of_card (lo _ ⟨y,hy,rfl⟩), lower_subset_of_card (hi _ ⟨y,hy,rfl⟩)⟩
      have sub := (all yu hu).1
      refine ⟨_,_,⟨sub,?_⟩,all⟩
      rw [measureReal_diff sub (Set.toFinite _).measurableSet]
      change rank Q D Y yu - rank Q D Y yl ≤ _
      linarith [hu.2,hl.1]
    · refine ⟨∅,∅,⟨Subset.rfl,by simp [div_nonneg (zero_le_one : (0:ℝ) ≤ 1) (Nat.cast_nonneg k)]⟩,?_⟩
      exact fun y hy => False.elim (occupied ⟨_,y,hy,rfl⟩)
  choose L U widths encloses using bracket
  refine ⟨L,U,widths,?_⟩
  intro y
  obtain ⟨j,hj⟩ := cover y
  exact ⟨j,encloses j y hj⟩

/-- Normalized counting measure on the sample indices. Working with
indices preserves repeated observations. -/
noncomputable def indexLaw (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

theorem indexLaw_probability {N : ℕ} (hN : 0 < N) : IsProbabilityMeasure (indexLaw N) := by
  constructor
  have h : (Measure.count (Set.univ : Set (Fin N))) = N := by
    rw [← Finset.coe_univ,Measure.count_apply_finset]
    simp
  change (N : ℝ≥0∞)⁻¹ * Measure.count univ = 1
  rw [h]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

theorem integral_indexLaw {N : ℕ} (f : Fin N → ℝ) :
    (∫ i, f i ∂indexLaw N) = (∑ i, f i) / N := by
  rw [indexLaw,integral_smul_measure,integral_count]
  simp [ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]

end DRSelection.FCLT.Brackets
