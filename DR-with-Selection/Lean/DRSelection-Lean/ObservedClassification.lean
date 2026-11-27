import ExhaustiveCases
import ConditionalLGR

/-! # The seven cases for an observed binary-selection law

Outcome exclusion equates the conditional and marginal outcome probabilities.
Sorting exclusion equates the local correlations across cells whenever the
outcome probability is interior. At a degenerate outcome margin it imposes no
restriction. The admissible set for the correlation remains the closed interval. -/
open MeasureTheory Set
open DRSelection.Gaussian DRSelection.Classification
noncomputable section
namespace DRSelection.Observed

variable {Ω : Type*} [MeasurableSpace Ω]

theorem classification_from_latent_events (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) (Y Ystar Dstar : Ω → ℝ)
    (hDstar : Measurable Dstar) (y : ℝ) (agree : (selected Dstar).EqOn Y Ystar)
    (nondeg : P.real (selected Dstar) ∈ Ioo (0 : ℝ) 1)
    (both_selected : cond P (cell Z true) (selected Dstar) ∈ Ioo (0 : ℝ) 1)
    (relevance : cond P (selected Dstar) (cell Z false) < cond P (selected Dstar) (cell Z true))
    (upper : cond P (selected Dstar) (cell Z true) < 1)
    (outcome_exclusion : ∀ z, cond P (Ystar ⁻¹' Iic y) (cell Z z) = P.real (Ystar ⁻¹' Iic y))
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (sorting_exclusion :
      P.real (Ystar ⁻¹' Iic y) ∈ Ioo (0 : ℝ) 1 →
      ∀ z, cellRho P (Ystar ⁻¹' Iic y) (selected Dstar) (cell Z z) = r) :
    let p := fun z => cond P (selected Dstar) (cell Z z)
    let q := subcdf P Z (selected Dstar) Y y
    let u := P.real (Ystar ⁻¹' Iic y)
    (∃ s : Score, margin s = u ∧ ∀ z, moment s (normalScore (p z)) r = q z) ∧
    Patterns u r (p false) (p true) (q false) (q true) ∧
    (¬IsBoundary (p false) (p true) (q false) (q true) ↔
      0 < q false ∧ q false < p false ∧ q false < q true ∧ q true-q false < p true-p false) ∧
    ((∃! sr : Score × ℝ, sr.2 ∈ Icc (-1 : ℝ) 1 ∧
        moment sr.1 (normalScore (p false)) sr.2 = q false ∧
        moment sr.1 (normalScore (p true)) sr.2 = q true) ↔
      ¬(q false = p false ∧ q true = p true) ∧ ¬(q false = 0 ∧ q true = 0)) := by
  dsimp only
  let A := Ystar ⁻¹' Iic y
  let D := selected Dstar
  let p := fun z => cond P D (cell Z z)
  let q := subcdf P Z D Y y
  let u := P.real A
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg,by
    have h := measureReal_mono (μ := P) (subset_univ A)
    simpa only [measureReal_univ_eq_one] using h⟩
  have hD : MeasurableSet D := hDstar measurableSet_Iic
  have pos := selected_cells_positive P hZ hD nondeg.1 both_selected
  have pin (z) : p z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(pos z).2.2,?_⟩
    cases z
    · exact relevance.trans upper
    · exact upper
  have bounds (z) : max (u+p z-1) 0 ≤ q z ∧ q z ≤ min u (p z) := by
    have h := conditional_bounds P A D (cell Z z) hD (hZ (measurableSet_singleton z)) (pos z).2.1
    dsimp only at h
    rw [outcome_exclusion z] at h
    change max (u+p z-1) 0 ≤ subcdf P Z D Ystar y z ∧ subcdf P Z D Ystar y z ≤ min u (p z) at h
    rwa [←observed_eq_latent P Z agree y z] at h
  have exists_score : ∃ s : Score, margin s = u ∧ ∀ z, moment s (normalScore (p z)) r = q z := by
    rcases eq_or_lt_of_le hu.1 with low | posU
    · refine ⟨.bottom,low,fun z => ?_⟩
      change 0 = q z
      obtain ⟨lo,hi⟩ := bounds z
      exact le_antisymm ((le_max_right _ _).trans lo) ((hi.trans (min_le_left _ _)).trans low.ge)
    rcases eq_or_lt_of_le hu.2 with high | ltU
    · refine ⟨.top,high.symm,fun z => ?_⟩
      change Phi (normalScore (p z)) = q z
      rw [normalScore_spec (pin z)]
      obtain ⟨lo,hi⟩ := bounds z
      have a := (le_max_left _ _).trans lo
      exact le_antisymm (by linarith) (hi.trans (min_le_right _ _))
    · have hui : u ∈ Ioo (0 : ℝ) 1 := ⟨posU,ltU⟩
      refine ⟨.finite (normalScore u), normalScore_spec hui, fun z => ?_⟩
      have h := (cellRho_spec P A D (cell Z z) hD (hZ (measurableSet_singleton z))
        (pos z).2.1 ((outcome_exclusion z).symm ▸ hui) (pin z)).2
      rw [outcome_exclusion z, sorting_exclusion hui z] at h
      exact h.trans (observed_eq_latent P Z agree y z).symm
  obtain ⟨s,hs,hsz⟩ := exists_score
  have cuts : normalScore (p false) < normalScore (p true) := by
    apply phi_strictMono.lt_iff_lt.mp
    rwa [normalScore_spec (pin false),normalScore_spec (pin true)]
  have full := gaussian_patterns s hr cuts
  rw [hs,normalScore_spec (pin false),normalScore_spec (pin true),hsz false,hsz true] at full
  have all_cases := no_boundary_iff_regular s hr cuts
  dsimp only at all_cases
  have identified := identified_iff s hr cuts
  rw [normalScore_spec (pin false),normalScore_spec (pin true),hsz false,hsz true] at all_cases identified
  exact ⟨⟨s,hs,hsz⟩,full,all_cases,identified⟩

end DRSelection.Observed
