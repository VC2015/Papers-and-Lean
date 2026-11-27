import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Empirical quantiles of a nonempty, uniformly weighted finite collection of splits. -/
open Finset MeasureTheory
namespace GenericML.FiniteSplits
noncomputable section

def ordered {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ := x ∘ Tuple.sort x

theorem ordered_eq_self {k : ℕ} (x : Fin k → ℝ) (h : Monotone x) : ordered x = x :=
  ((Tuple.comp_sort_eq_comp_iff_monotone (σ := Equiv.refl _) (f := x)).2 h).symm

def average {k : ℕ} (x : Fin k → ℝ) : ℝ := (∑ i, x i) / k

def fraction {k : ℕ} (P : Fin k → Prop) : ℝ := by
  classical
  exact average (fun i => if P i then 1 else 0)

private theorem fraction_sort {k : ℕ} (x : Fin k → ℝ) (P : ℝ → Prop) :
    fraction (fun i => P (ordered x i)) = fraction (fun i => P (x i)) := by
  classical
  unfold fraction average ordered
  congr 1
  exact Equiv.sum_comp (Tuple.sort x) (fun i => if P (x i) then (1:ℝ) else 0)

private theorem fraction_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    fraction P = ((univ.filter P).card : ℝ) / k := by
  classical
  unfold fraction average
  congr 1
  rw [← Finset.sum_boole (α := ℝ) P univ]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

def loRank {k : ℕ} (hk : 0 < k) (u : ℝ) (_hu : 0 < u) (hu' : u < 1) : Fin k :=
  ⟨⌈u * k⌉₊ - 1, by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hc : ⌈u * k⌉₊ ≤ k := Nat.ceil_le.mpr (by nlinarith)
    omega⟩

def hiRank {k : ℕ} (hk : 0 < k) (u : ℝ) (hu : 0 < u) (hu' : u < 1) : Fin k :=
  ⟨⌊u * k⌋₊, by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)⟩

def weight (k : ℕ) (u : ℝ) : ℝ :=
  (⌊u * k⌋₊ : ℝ) / ((⌊u * k⌋₊ : ℝ) + (⌈u * k⌉₊ : ℝ))

/-- The convex combination of the lower and upper empirical quantiles in Section 4. -/
def quantile {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (u : ℝ) (hu : 0 < u) (hu' : u < 1) : ℝ :=
  weight k u * ordered x (loRank hk u hu hu') +
  (1-weight k u) * ordered x (hiRank hk u hu hu')

private theorem quantile_between {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (u : ℝ)
    (hu : 0 < u) (hu' : u < 1) :
    ordered x (loRank hk u hu hu') ≤ quantile hk x u hu hu' ∧
    quantile hk x u hu hu' ≤ ordered x (hiRank hk u hu hu') := by
  have hp : 0 < u * (k : ℝ) := mul_pos hu (by exact_mod_cast hk)
  have hceil : ⌈u * k⌉₊ ≤ ⌊u * k⌋₊ + 1 := Nat.ceil_le.mpr (by
    push_cast; exact (Nat.lt_floor_add_one _).le)
  have hidx : loRank hk u hu hu' ≤ hiRank hk u hu hu' := by
    change ⌈u * k⌉₊ - 1 ≤ ⌊u * k⌋₊; omega
  have hab := Tuple.monotone_sort x hidx
  change ordered x _ ≤ ordered x _ at hab
  have hw : 0 ≤ weight k u := by unfold weight; positivity
  have hc : (0:ℝ) < ⌈u * k⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hp
  have hw' : weight k u ≤ 1 := by
    unfold weight
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  unfold quantile
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hab)]
  · nlinarith [mul_nonneg hw (sub_nonneg.mpr hab)]

/-- Ties may occur at either adjacent order statistic. Strict tail events handle both. -/
theorem quantileRanks {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (u : ℝ)
    (hu : 0 < u) (hu' : u < 1) :
    fraction (fun i => x i < quantile hk x u hu hu') ≤ u ∧
    fraction (fun i => quantile hk x u hu hu' < x i) ≤ 1-u := by
  classical
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := quantile_between hk x u hu hu'
  have mono : Monotone (ordered x) := Tuple.monotone_sort x
  let q := quantile hk x u hu hu'
  constructor
  · change fraction (fun i => x i < q) ≤ u
    rw [← fraction_sort x (fun z => z < q), fraction_card]
    have hs : univ.filter (fun i => ordered x i < q) ⊆ Iio (hiRank hk u hu hu') := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra! bad
      exact (not_lt_of_ge (h.2.trans (mono bad))) (mem_filter.mp hi).2
    have he := card_le_card hs
    rw [Fin.card_Iio] at he
    apply (div_le_iff₀ hk').mpr
    exact (show (_:ℝ) ≤ (⌊u * k⌋₊ : ℝ) by exact_mod_cast he).trans (Nat.floor_le (by positivity))
  · change fraction (fun i => q < x i) ≤ 1-u
    rw [← fraction_sort x (fun z => q < z), fraction_card]
    have hs : univ.filter (fun i => q < ordered x i) ⊆ Ioi (loRank hk u hu hu') := by
      intro i hi
      apply Finset.mem_Ioi.mpr
      by_contra! bad
      exact (not_lt_of_ge ((mono bad).trans h.1)) (mem_filter.mp hi).2
    have he := card_le_card hs
    rw [Fin.card_Ioi] at he
    have hc : 0 < ⌈u * k⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hle : ⌈u * k⌉₊ ≤ k := Nat.ceil_le.mpr (by nlinarith)
    change _ ≤ k - 1 - (⌈u * k⌉₊ - 1) at he
    have hs' : (univ.filter (fun i => q < ordered x i)).card + ⌈u * k⌉₊ ≤ k := by omega
    have hr : ((univ.filter (fun i => q < ordered x i)).card : ℝ) + (⌈u * k⌉₊ : ℝ) ≤ k := by exact_mod_cast hs'
    apply (div_le_iff₀ hk').mpr
    nlinarith [Nat.le_ceil (u * k)]

end
end GenericML.FiniteSplits
