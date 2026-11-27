import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The first two boundary cases of sample-selection identification

Write `u = Φ(μ)` for the outcome marginal, `p` for the selection
probability, and `C u p r` for their joint probability at correlation `r`.
Both results describe all solutions, including `u = 0` and `u = 1`, from
the stated Fréchet bounds, endpoint values, and monotonicity.
-/

namespace DRSelection.BoundaryCases

open Set

/-- Properties of the Gaussian probability curve used in Appendix A.2.
Strict increase on the closed correlation interval is required only when
both marginal probabilities are interior. -/
structure CurveProperties (C : ℝ → ℝ → ℝ → ℝ) : Prop where
  bounds : ∀ {u p r : ℝ}, u ∈ Icc 0 1 → p ∈ Ioo 0 1 → r ∈ Icc (-1) 1 →
    max (u + p - 1) 0 ≤ C u p r ∧ C u p r ≤ min u p
  left : ∀ {u p : ℝ}, u ∈ Icc 0 1 → p ∈ Ioo 0 1 →
    C u p (-1) = max (u + p - 1) 0
  right : ∀ {u p : ℝ}, u ∈ Icc 0 1 → p ∈ Ioo 0 1 → C u p 1 = min u p
  strict : ∀ {u p : ℝ}, u ∈ Ioo 0 1 → p ∈ Ioo 0 1 →
    StrictMonoOn (C u p) (Icc (-1) 1)

/-- Case (1). At an interior outcome margin the upper correlation endpoint
is necessary; at the saturated outcome margin every correlation works. -/
theorem both_selected_probabilities {C : ℝ → ℝ → ℝ → ℝ} (hC : CurveProperties C)
    {u p₀ p₁ r : ℝ} (hu : u ∈ Icc 0 1) (hr : r ∈ Icc (-1) 1)
    (h₀ : 0 < p₀) (horder : p₀ < p₁) (h₁ : p₁ < 1) :
    (C u p₀ r = p₀ ∧ C u p₁ r = p₁) ↔
      u = 1 ∨ (p₁ ≤ u ∧ u < 1 ∧ r = 1) := by
  have hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 := ⟨h₀, horder.trans h₁⟩
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := ⟨h₀.trans horder, h₁⟩
  constructor
  · rintro ⟨_, heq⟩
    by_cases hsat : u = 1
    · exact Or.inl hsat
    · have hub : p₁ ≤ min u p₁ := heq.ge.trans (hC.bounds hu hp₁ hr).2
      have hpu := hub.trans (min_le_left u p₁)
      have hui : u ∈ Ioo (0 : ℝ) 1 := ⟨hp₁.1.trans_le hpu, lt_of_le_of_ne hu.2 hsat⟩
      have htop : (1 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, le_rfl⟩
      have hat : C u p₁ 1 = p₁ := (hC.right hu hp₁).trans (min_eq_right hpu)
      exact Or.inr ⟨hpu, hui.2, (hC.strict hui hp₁).injOn hr htop (heq.trans hat.symm)⟩
  · rintro (rfl | ⟨hpu, _, rfl⟩)
    · have saturated (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : C 1 p r = p := by
        have h := hC.bounds hu hp hr
        have hlo := (le_max_left (1 + p - 1) 0).trans h.1
        have hhi := h.2.trans (min_le_right 1 p)
        linarith
      exact ⟨saturated p₀ hp₀, saturated p₁ hp₁⟩
    · exact ⟨(hC.right hu hp₀).trans (min_eq_right (horder.le.trans hpu)),
             (hC.right hu hp₁).trans (min_eq_right hpu)⟩

/-- Case (2). Both zero joint probabilities force the lower correlation
endpoint at a positive outcome margin; at a zero margin every correlation works. -/
theorem both_zero_probabilities {C : ℝ → ℝ → ℝ → ℝ} (hC : CurveProperties C)
    {u p₀ p₁ r : ℝ} (hu : u ∈ Icc 0 1) (hr : r ∈ Icc (-1) 1)
    (h₀ : 0 < p₀) (horder : p₀ < p₁) (h₁ : p₁ < 1) :
    (C u p₀ r = 0 ∧ C u p₁ r = 0) ↔
      u = 0 ∨ (0 < u ∧ u ≤ 1 - p₁ ∧ r = -1) := by
  have hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 := ⟨h₀, horder.trans h₁⟩
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := ⟨h₀.trans horder, h₁⟩
  constructor
  · rintro ⟨_, heq⟩
    by_cases hzero : u = 0
    · exact Or.inl hzero
    · have hlow := (le_max_left (u + p₁ - 1) 0).trans (hC.bounds hu hp₁ hr).1
      have hsum : u + p₁ - 1 ≤ 0 := heq ▸ hlow
      have hpu : u ≤ 1 - p₁ := by linarith
      have hui : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu.1 (Ne.symm hzero), by linarith [hp₁.1]⟩
      have hbot : (-1 : ℝ) ∈ Icc (-1) 1 := ⟨le_rfl, by norm_num⟩
      have hat : C u p₁ (-1) = 0 := (hC.left hu hp₁).trans (max_eq_right hsum)
      exact Or.inr ⟨hui.1, hpu, (hC.strict hui hp₁).injOn hr hbot (heq.trans hat.symm)⟩
  · rintro (rfl | ⟨_, hpu, rfl⟩)
    · have saturated (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : C 0 p r = 0 := by
        have h := hC.bounds hu hp hr
        exact le_antisymm (h.2.trans (min_le_left 0 p)) ((le_max_right _ _).trans h.1)
      exact ⟨saturated p₀ hp₀, saturated p₁ hp₁⟩
    · exact ⟨(hC.left hu hp₀).trans (max_eq_right (by linarith)),
             (hC.left hu hp₁).trans (max_eq_right (by linarith))⟩

end DRSelection.BoundaryCases
