import Mathlib.Tactic.CasesM
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Observable boundary patterns for the two selection equations

For selected probabilities `q₀,q₁` and propensity scores `p₀,p₁`,
the paper's observable CDFs are `q₀+1-p₀,q₁+1-p₁`.
The six boundary conditions are stated as equivalences for each admissible
parameter pair. Overlapping boundary descriptions give the same parameters. -/
namespace DRSelection.Classification

/-- Which of the seven observable patterns occurs, including the value of the
outcome margin and correlation whenever identified. -/
def Patterns (u r p₀ p₁ q₀ q₁ : ℝ) : Prop :=
  ((q₀ = p₀ ∧ q₁ = p₁) ↔ (u = 1 ∨ (p₁ ≤ u ∧ u < 1 ∧ r = 1))) ∧
  ((q₀ = 0 ∧ q₁ = 0) ↔ (u = 0 ∨ (0 < u ∧ u ≤ 1 - p₁ ∧ r = -1))) ∧
  ((q₁ = q₀ ∧ 0 < q₀) ↔ (0 < u ∧ u ≤ p₀ ∧ r = 1 ∧ u = q₁)) ∧
  ((q₁ < p₁ ∧ q₀ = p₀) ↔ (p₀ ≤ u ∧ u < p₁ ∧ r = 1 ∧ u = q₁)) ∧
  ((0 < q₁ ∧ q₀ = 0) ↔
    (1-p₁ < u ∧ u ≤ 1-p₀ ∧ r = -1 ∧ u = q₁+1-p₁)) ∧
  ((q₁-q₀ = p₁-p₀ ∧ q₁ < p₁) ↔
    (1-p₀ ≤ u ∧ u < 1 ∧ r = -1 ∧ u = q₁+1-p₁)) ∧
  ((0 < q₀ ∧ q₀ < p₀ ∧ q₀ < q₁ ∧ q₁-q₀ < p₁-p₀) ↔
    (0 < u ∧ u < 1 ∧ -1 < r ∧ r < 1))

/-- Shapes of the two observed probabilities for the extreme outcome margins,
the perfectly correlated normals, and the nonsingular Gaussian law. -/
inductive Shape (u r p₀ p₁ q₀ q₁ : ℝ) : Prop
  | zero (margin : u = 0) (fst : q₀ = 0) (snd : q₁ = 0)
  | one (margin : u = 1) (fst : q₀ = p₀) (snd : q₁ = p₁)
  | upper (lo : 0 < u) (hi : u < 1) (corr : r = 1)
      (fst : q₀ = min u p₀) (snd : q₁ = min u p₁)
  | lower (lo : 0 < u) (hi : u < 1) (corr : r = -1)
      (fst : q₀ = max (u+p₀-1) 0) (snd : q₁ = max (u+p₁-1) 0)
  | regular (lo : 0 < u) (hi : u < 1) (left : -1 < r) (right : r < 1)
      (fstPos : 0 < q₀) (fstLt : q₀ < p₀) (diffPos : q₀ < q₁)
      (diffLt : q₁-q₀ < p₁-p₀)

theorem patterns_of_shape {u r p₀ p₁ q₀ q₁ : ℝ}
    (h₀ : 0 < p₀) (ho : p₀ < p₁) (h₁ : p₁ < 1)
    (h : Shape u r p₀ p₁ q₀ q₁) : Patterns u r p₀ p₁ q₀ q₁ := by
  unfold Patterns
  cases h
  case' upper lo hi corr a b =>
    simp only [min_def] at a b
    split at a <;> split at b
  case' lower lo hi corr a b =>
    simp only [max_def] at a b
    split at a <;> split at b
  all_goals
    (repeat' apply And.intro) <;> apply Iff.intro <;> intro h <;>
      (casesm* _ ∨ _, _ ∧ _) <;>
      first
      | left; linarith
      | (right; repeat' apply And.intro) <;> linarith
      | (repeat' apply And.intro) <;> linarith

end DRSelection.Classification
