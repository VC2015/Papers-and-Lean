import Mathlib.Algebra.BigOperators.Module
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Abel

/-! A multiplier sum with ordered, nonnegative weights is a nonnegative
mixture of ordinary partial sums. We apply the identity to the positive and
negative parts separately, so that the rows need not be symmetric. -/
open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite Abel summation, retaining the terminal weight. -/
theorem weighted_prefix_identity (a : ℕ → ℝ) (x : ℕ → E) (n : ℕ) :
    ∑ i ∈ range n, a i • x i =
      (∑ i ∈ range n, (a i - a (i+1)) • (∑ j ∈ range (i+1), x j)) +
        a n • (∑ j ∈ range n, x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => (a i-a (i+1)) • _)]
    simp only [sub_smul, sum_range_succ, smul_add]
    abel

/-- Freeze the multiplier values and bound the norm by ordinary partial
sum norms; padding the decreasing weights by zero removes the terminal
term. -/
theorem norm_weighted_le_prefix (a : ℕ → ℝ) (x : ℕ → E) (n : ℕ) (last : a n = 0)
    (decr : ∀ i<n, a (i+1) ≤ a i) :
    ‖∑ i ∈ range n, a i • x i‖ ≤
      ∑ i ∈ range n, (a i - a (i+1)) * ‖∑ j ∈ range (i+1), x j‖ := by
  rw [weighted_prefix_identity, last, zero_smul, add_zero]
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (decr _ (mem_range.mp hi)))]

/-- Extend an ordered vector of rows by zero. -/
def orderedRows {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → E) (j : ℕ) : E :=
  if hj : j<n then x (σ ⟨j,hj⟩) else 0

/-- Separate positive and negative weights, sort each family independently,
and reduce both terms to prefixes of permutations of the original rows. -/
theorem signed_weighted_prefix {n : ℕ} (w : Fin n → ℝ) (x : Fin n → E)
    (σ τ : Equiv.Perm (Fin n)) (a b : ℕ → ℝ)
    (ha : ∀ i : Fin n, a i = max (w (σ i)) 0)
    (hb : ∀ i : Fin n, b i = max (-w (τ i)) 0)
    (az : a n = 0) (bz : b n = 0)
    (da : ∀ i<n, a (i+1) ≤ a i) (db : ∀ i<n, b (i+1) ≤ b i) :
    ‖∑ i, w i • x i‖ ≤
      (∑ i ∈ range n, (a i-a (i+1)) * ‖∑ j ∈ range (i+1), orderedRows σ x j‖) +
      (∑ i ∈ range n, (b i-b (i+1)) * ‖∑ j ∈ range (i+1), orderedRows τ x j‖) := by
  have reidx (π : Equiv.Perm (Fin n)) (c : ℕ → ℝ) (v : Fin n → ℝ)
      (hc : ∀ i : Fin n, c i = v (π i)) :
      (∑ j ∈ range n, c j • orderedRows π x j) = ∑ j, v j • x j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [orderedRows,hc] using (Equiv.sum_comp π (fun j => v j • x j))
  have split : (∑ i, w i • x i) =
      (∑ i ∈ range n, a i • orderedRows σ x i) -
        (∑ i ∈ range n, b i • orderedRows τ x i) := by
    rw [reidx σ a (fun i => max (w i) 0) ha,reidx τ b (fun i => max (-w i) 0) hb,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sub_smul]
    congr 1
    rcases le_total (w i) 0 with hi|hi
    · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
  rw [split]
  exact (norm_sub_le _ _).trans (add_le_add (norm_weighted_le_prefix a _ n az da)
    (norm_weighted_le_prefix b _ n bz db))

end DRSelection.DonskerMultiplier
