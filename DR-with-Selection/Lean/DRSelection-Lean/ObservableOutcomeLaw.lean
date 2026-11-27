import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! If outcome exclusion concerns the entire outcome distribution, its common
law must dominate both observed selected submeasures. Their least upper bound
in the lattice of measures describes exactly how much mass the observations
require on either side of any cutoff. -/
open Set MeasureTheory
open scoped ENNReal
namespace DRSelection.OutcomeLaw

variable {Y : Type*} [MeasurableSpace Y]

/-- In each instrument arm the common population law splits into the observed
selected law and an unrestricted nonselected submeasure. -/
noncomputable def Compatible (q₀ q₁ F : Measure Y) : Prop :=
  F univ = 1 ∧ ∃ u₀ u₁ : Measure Y, q₀ + u₀ = F ∧ q₁ + u₁ = F

theorem compatible_iff (q₀ q₁ F : Measure Y) [IsFiniteMeasure q₀] [IsFiniteMeasure q₁] :
    Compatible q₀ q₁ F ↔ F univ = 1 ∧ q₀ ⊔ q₁ ≤ F := by
  constructor
  · rintro ⟨mass,u,v,hu,hv⟩
    exact ⟨mass,sup_le (hu ▸ Measure.le_add_right (le_refl q₀))
      (hv ▸ Measure.le_add_right (le_refl q₁))⟩
  · rintro ⟨mass,h⟩
    exact ⟨mass,F-q₀,F-q₁,by rw [add_comm,Measure.sub_add_cancel_of_le (le_trans le_sup_left h)],
      by rw [add_comm,Measure.sub_add_cancel_of_le (le_trans le_sup_right h)]⟩

/-- A candidate mass on a measurable event is attainable exactly when the
required mass fits both on the event and on its complement. Each extra mass
is placed at one point on its respective side. -/
theorem sharp_full_law (q₀ q₁ : Measure Y) [IsFiniteMeasure q₀] [IsFiniteMeasure q₁]
    (B : Set Y) (hB : MeasurableSet B) (p q : Y) (hp : p ∈ B) (hq : q ∉ B)
    (x : ℝ≥0∞) :
    (∃ F : Measure Y, Compatible q₀ q₁ F ∧ F B = x) ↔
      (q₀ ⊔ q₁) B ≤ x ∧ x + (q₀ ⊔ q₁) Bᶜ ≤ 1 := by
  let H := q₀ ⊔ q₁
  constructor
  · rintro ⟨F,hF,rfl⟩
    obtain ⟨one,leF⟩ := (compatible_iff _ _ _).mp hF
    exact ⟨leF B,(add_le_add_left (leF Bᶜ) _).trans_eq ((measure_add_measure_compl hB).trans one)⟩
  · rintro ⟨lower,upper⟩
    change H B ≤ x at lower
    change x + H Bᶜ ≤ 1 at upper
    let a := x - H B
    let b := 1 - (x + H Bᶜ)
    let F := H + a • Measure.dirac p + b • Measure.dirac q
    have Fb : F B = x := by
      simp only [F,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hB,
        Set.indicator_of_mem hp,Set.indicator_of_not_mem hq,Pi.one_apply,mul_one,mul_zero,add_zero]
      exact add_tsub_cancel_of_le lower
    have one : F univ = 1 := by
      simp only [F,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
      calc
        H univ + a + b = (H B + a) + H Bᶜ + b := by rw [← measure_add_measure_compl hB]; ac_rfl
        _ = x + H Bᶜ + b := by rw [show H B + a = x from add_tsub_cancel_of_le lower]
        _ = 1 := add_tsub_cancel_of_le upper
    exact ⟨F,(compatible_iff _ _ _).mpr ⟨one,Measure.le_add_right (Measure.le_add_right (le_refl H))⟩,Fb⟩

end DRSelection.OutcomeLaw
