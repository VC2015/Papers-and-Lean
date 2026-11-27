import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Semiring

/-! Pointwise brackets for a signed, marked threshold. A parameter net controls
the two coefficient functions. The indicator can jump only in one selected
threshold strip, even if its coefficient changes sign. -/
open Set MeasureTheory
noncomputable section
namespace DRSelection.FCLT.Brackets
open Classical

variable {Ω Θ : Type*}

/-- One coordinate of the score as a smooth part plus a selected threshold jump. -/
noncomputable def marked (a b : Ω → ℝ) (D : Set Ω) (Y : Ω → ℝ) (y : ℝ) (w : Ω) : ℝ :=
  a w + if w ∈ D ∧ Y w ≤ y then b w else 0

noncomputable def strip (D : Set Ω) (Y : Ω → ℝ) (l u : ℝ) : Set Ω := {w | w ∈ D ∧ l < Y w ∧ Y w ≤ u}

noncomputable def radius (D : Set Ω) (Y : Ω → ℝ) (l u η B : ℝ) (w : Ω) : ℝ :=
  2*η + if w ∈ strip D Y l u then B else 0

/-- Around the lower grid cutoff, a perturbation of size η in each coefficient
contributes 2η. The extra cost B occurs only on the selected strip. -/
theorem pointwise {a b a₀ b₀ : Ω → ℝ} {D : Set Ω} {Y : Ω → ℝ} {l y u η B : ℝ}
    (hl : l ≤ y) (hu : y ≤ u) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (ha : ∀ w, |a w-a₀ w| ≤ η) (hb : ∀ w, |b w-b₀ w| ≤ η)
    (bound : ∀ w ∈ D, |b w| ≤ B) (w : Ω) :
    |marked a b D Y y w - marked a₀ b₀ D Y l w| ≤ radius D Y l u η B w := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp (ha w)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp (hb w)
  by_cases hD : w ∈ D
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (bound w hD)
    rcases le_or_gt (Y w) l with h | h
    · simp [marked,radius,strip,hD,h,h.trans hl,not_lt.mpr h,abs_le]
      constructor <;> linarith
    · by_cases h' : Y w ≤ y
      · simp [marked,radius,strip,hD,h,h',h'.trans hu,not_le.mpr h,abs_le]
        constructor <;> linarith
      · by_cases hu' : Y w ≤ u <;>
          simp [marked,radius,strip,hD,h,h',hu',not_le.mpr h,abs_le] <;> constructor <;> linarith
  · simp [marked,radius,strip,hD,abs_le]
    constructor <;> linarith

/-- The squared L² width of the bracket is controlled by its parameter mesh
and by the actual probability of its selected strip. -/
theorem squared_width [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set Ω} {Y : Ω → ℝ} {l u η B : ℝ} (hD : MeasurableSet D) (hY : Measurable Y)
    (mass : ℝ) (hm : P.real (strip D Y l u) ≤ mass) :
    (∫ w, (2 * radius D Y l u η B w)^2 ∂P) ≤ 32*η^2 + 8*B^2*mass := by
  let S := strip D Y l u
  have hs : MeasurableSet S := hD.inter ((measurableSet_lt measurable_const hY).inter
    (measurableSet_le hY measurable_const))
  let I := S.indicator (1 : Ω → ℝ)
  have hi : Integrable I P := (integrable_const 1).indicator hs
  have hr : (fun w => (2 * radius D Y l u η B w)^2) =
      fun w => 16*η^2 + (16*η*B+4*B^2) * I w := by
    funext w
    by_cases h : w ∈ S <;> simp [radius,I,show strip D Y l u = S from rfl,h] <;> ring
  have hi' : (∫ w, I w ∂P) = P.real S := integral_indicator_one hs
  rw [hr, integral_add (integrable_const _) (hi.const_mul _),integral_const,integral_const_mul,hi',
    measureReal_univ_eq_one,one_smul]
  have he : P.real S ≤ 1 := by simpa using (measureReal_mono (μ:=P) (subset_univ S))
  have hnn : 0 ≤ P.real S := measureReal_nonneg
  change 16*η^2+(16*η*B+4*B^2)*P.real S ≤ 32*η^2+8*B^2*mass
  change P.real S ≤ mass at hm
  calc
    _ ≤ 16*η^2 + (16*η^2+8*B^2)*P.real S := by
      have := mul_nonneg (sq_nonneg (4*η-2*B)) hnn
      nlinarith
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr he),
      mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hm)]

end DRSelection.FCLT.Brackets
