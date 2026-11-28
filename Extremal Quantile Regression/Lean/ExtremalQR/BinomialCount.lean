import ExtremalQR.PointProcess
import Mathlib.Data.Finset.Powerset

/-! # Exact rare-event counts

For independent observations, a specified set of successes has a product probability.
Summing this probability over all subsets of a given size gives the distribution of the count.
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ExtremalQR.PointProcess

/-- The observation indices whose marks lie in a measurable cell. -/
noncomputable def hitIndices {Ω E : Type*} {n : ℕ} (Y : Fin n → Ω → E)
    (A : Set E) (ω : Ω) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => Y i ω ∈ A)

section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Fin n → Ω → E) (A : Set E)
    (hA : MeasurableSet A) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (p : ℝ) (hmarg : ∀ i, P.real (Y i ⁻¹' A) = p)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private theorem hit_fiber (s : Finset (Fin n)) :
    hitIndices Y A ⁻¹' {s} = ⋂ i, Y i ⁻¹' (if i ∈ s then A else Aᶜ) := by
  classical
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_iInter]
  constructor
  · intro he i
    have hi : i ∈ hitIndices Y A ω ↔ i ∈ s := he ▸ Iff.rfl
    have hmem : Y i ω ∈ A ↔ i ∈ s := by simpa only [hitIndices, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    by_cases h : i ∈ s
    · simpa [h] using hmem.mpr h
    · simpa [h] using (fun ha => h (hmem.mp ha) : Y i ω ∉ A)
  · intro h
    ext i
    specialize h i
    by_cases hi : i ∈ s <;> simp_all [hitIndices]

include hA hY in
private theorem measurable_hit_fiber (s : Finset (Fin n)) :
    MeasurableSet (hitIndices Y A ⁻¹' {s}) := by
  rw [hit_fiber]
  apply MeasurableSet.iInter
  intro i
  apply hY i
  split <;> simp_all

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private theorem count_fiber (j : ℕ) :
    {ω | (hitIndices Y A ω).card = j} =
      hitIndices Y A ⁻¹' ↑((Finset.univ : Finset (Fin n)).powersetCard j) := by
  ext ω
  simp

include hA hY in
private theorem measurable_count_fiber (j : ℕ) :
    MeasurableSet {ω | (hitIndices Y A ω).card = j} := by
  classical
  rw [count_fiber]
  have eq : hitIndices Y A ⁻¹' ↑((Finset.univ : Finset (Fin n)).powersetCard j) =
      ⋃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j, hitIndices Y A ⁻¹' {s} := by
    ext ω
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => measurable_hit_fiber Y A hA hY s

include hA hY in
/-- Counting at most r successes is a measurable event. -/
theorem measurableSet_count_le (r : ℕ) : MeasurableSet {ω | (hitIndices Y A ω).card ≤ r} := by
  classical
  have eq : {ω | (hitIndices Y A ω).card ≤ r} =
      ⋃ j ∈ Finset.range (r+1), {ω | (hitIndices Y A ω).card = j} := by
    ext ω
    simp [Nat.lt_succ_iff]
  rw [eq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurable_count_fiber Y A hA hY j

include hA hY hind hmarg

/-- A prescribed pattern of hits and misses has a product probability. -/
theorem iid_hit_pattern_probability (s : Finset (Fin n)) :
    P.real (hitIndices Y A ⁻¹' {s}) = p ^ s.card * (1-p) ^ (n-s.card) := by
  classical
  let C (i : Fin n) := if i ∈ s then A else Aᶜ
  have hC (i : Fin n) : MeasurableSet (C i) := by dsimp [C]; split <;> simp_all
  have hfac := hind.measure_inter_preimage_eq_mul (sets := C) Finset.univ (fun i _ => hC i)
  simp only [Finset.mem_univ, iInter_true] at hfac
  rw [hit_fiber]
  change (P (⋂ i, Y i ⁻¹' C i)).toReal = _
  rw [hfac, ENNReal.toReal_prod]
  have hprob (i : Fin n) : (P (Y i ⁻¹' C i)).toReal =
      s.piecewise (fun _ => p) (fun _ => 1-p) i := by
    by_cases hi : i ∈ s
    · simpa [C, Finset.piecewise, hi] using hmarg i
    · simp only [C, Finset.piecewise, if_neg hi]
      change P.real ((Y i ⁻¹' A)ᶜ) = _
      rw [measureReal_compl ((hY i) hA), measureReal_univ_eq_one, hmarg]
  simp only [hprob, Finset.prod_piecewise, Finset.univ_inter]
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have hdiff : (Finset.univ \ s).card = n - s.card := by omega
  simp [hdiff]

/-- The probability of exactly j hits, including j greater than the sample size. -/
theorem iid_count_eq_probability (j : ℕ) :
    P.real {ω | (hitIndices Y A ω).card = j} = (n.choose j : ℝ) * p^j * (1-p)^(n-j) := by
  classical
  rw [count_fiber, ← sum_measureReal_preimage_singleton _ (fun s _ => measurable_hit_fiber Y A hA hY s)]
  let S := (Finset.univ : Finset (Fin n)).powersetCard j
  calc
    _ = ∑ _s ∈ S, p ^ j * (1-p)^(n-j) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [iid_hit_pattern_probability P Y A hA hY hind p hmarg s, (Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [S, Finset.card_powersetCard, mul_assoc]

/-- The probability of at most r hits is the corresponding finite binomial sum. -/
theorem iid_count_le_probability (r : ℕ) :
    P.real {ω | (hitIndices Y A ω).card ≤ r} =
      ∑ j ∈ Finset.range (r+1), (n.choose j : ℝ) * p^j * (1-p)^(n-j) := by
  classical
  let count (ω : Ω) := (hitIndices Y A ω).card
  have eq : {ω | (hitIndices Y A ω).card ≤ r} = count ⁻¹' ↑(Finset.range (r+1)) := by
    ext ω
    simp [count, Nat.lt_succ_iff]
  rw [eq, ← sum_measureReal_preimage_singleton _ (fun j _ => measurable_count_fiber Y A hA hY j)]
  exact Finset.sum_congr rfl fun j _ => iid_count_eq_probability P Y A hA hY hind p hmarg j

end

end ExtremalQR.PointProcess
