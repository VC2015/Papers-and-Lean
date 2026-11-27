import GaussianIdentification
import Mathlib.MeasureTheory.Measure.Real

/-! Observed-law reduction and point identification for binary instruments.
The latent LGR hypotheses are stated before applying either exclusion.
The observable statistics only use outcomes on the selected sample. -/

open MeasureTheory Set
noncomputable section

namespace DRSelection.Observed
open DRSelection.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Selection follows the Section 2 convention. -/
def selected (Dstar : Ω → ℝ) : Set Ω := Dstar ⁻¹' Iic 0

/-- Conditional probability given a discrete conditioning event. -/
def cond (P : Measure Ω) (A B : Set Ω) : ℝ := P.real (A ∩ B) / P.real B

/-- The instrument cell with value z. -/
def cell (Z : Ω → Bool) (z : Bool) : Set Ω := Z ⁻¹' {z}

/-- Observed selected-outcome subdistribution at threshold y. -/
def subcdf (P : Measure Ω) (Z : Ω → Bool) (D : Set Ω)
    (Y : Ω → ℝ) (y : ℝ) (z : Bool) : ℝ :=
  cond P ((Y ⁻¹' Iic y) ∩ D) (cell Z z)

/-- Conditional probabilities at the two observed cells are genuine probabilities
under the paper's original nondegeneracy restrictions. Both selected cells have mass. -/
theorem selected_cells_positive (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) {D : Set Ω}
    (hmD : MeasurableSet D) (hD : 0 < P.real D) (hz : cond P (cell Z true) D ∈ Ioo (0 : ℝ) 1) :
    ∀ z, 0 < P.real (D ∩ cell Z z) ∧ 0 < P.real (cell Z z) ∧ 0 < cond P D (cell Z z) := by
  have ht : 0 < P.real (cell Z true ∩ D) := (div_pos_iff_of_pos_right hD).mp hz.1
  have hlt : P.real (cell Z true ∩ D) < P.real D := by
    simpa only [one_mul] using (div_lt_iff₀ hD).mp hz.2
  have hjoin : (D ∩ cell Z true) ∪ (D ∩ cell Z false) = D := by
    ext ω
    cases hv : Z ω <;> simp [cell,hv]
  have hdj : Disjoint (D ∩ cell Z true) (D ∩ cell Z false) := by
    apply disjoint_left.mpr
    intro ω h1 h2
    have ht' : Z ω = true := h1.2
    have hf' : Z ω = false := h2.2
    simp [ht'] at hf'
  have hplus : P.real (D ∩ cell Z true) + P.real (D ∩ cell Z false) = P.real D := by
    rw [← measureReal_union hdj (hmD.inter (hZ (measurableSet_singleton false))), hjoin]
  intro z
  have hpos : 0 < P.real (D ∩ cell Z z) := by
    cases z
    · rw [inter_comm (cell Z true) D] at hlt
      linarith
    · simpa only [inter_comm] using ht
  have hc := hpos.trans_le (measureReal_mono inter_subset_right)
  exact ⟨hpos,hc,div_pos hpos hc⟩

/-- The inverse normal link is only used at attained, interior probabilities. -/
def normalScore : ℝ → ℝ := Function.invFun Phi

theorem recover_cutoff {p n : ℝ} (hn : Phi n = p) : normalScore p = n := by
  rw [← hn]
  exact Function.leftInverse_invFun phi_strictMono.injective n

/-- Replacing a latent wage by the observed wage on the selected sample leaves
the joint selected-outcome subdistribution in every instrument cell unchanged. -/
theorem observed_eq_latent (P : Measure Ω) (Z : Ω → Bool) {D : Set Ω}
    {Y Ystar : Ω → ℝ} (agree : D.EqOn Y Ystar) (y : ℝ) (z : Bool) :
    subcdf P Z D Y y z = subcdf P Z D Ystar y z := by
  have he : (Y ⁻¹' Iic y) ∩ D = (Ystar ⁻¹' Iic y) ∩ D := by
    ext ω
    change (Y ω ≤ y ∧ ω ∈ D) ↔ (Ystar ω ≤ y ∧ ω ∈ D)
    constructor <;> rintro ⟨hw, hD⟩
    · exact ⟨(agree hD) ▸ hw, hD⟩
    · exact ⟨(agree hD).symm ▸ hw, hD⟩
  unfold subcdf
  rw [he]

/-- A finite-score, interior local Gaussian representation of the two cells,
prior to restrictions on how the outcome and sorting scores vary with z. -/
structure CellLGR (P : Measure Ω) (Z : Ω → Bool) (Ystar Dstar : Ω → ℝ) (y : ℝ) where
  outcome : Bool → ℝ
  cutoff : Bool → ℝ
  sorting : Bool → ℝ
  selection_marginal : ∀ z, Phi (cutoff z) = cond P (selected Dstar) (cell Z z)
  outcome_marginal : ∀ z, Phi (outcome z) = cond P (Ystar ⁻¹' Iic y) (cell Z z)
  joint : ∀ z, Phi2 (outcome z) (cutoff z) (sorting z) = subcdf P Z (selected Dstar) Ystar y z

/-- Under the two exclusions, the observed probabilities indexed by z identify
the common finite outcome score and interior sorting coefficient (Theorem 2.1).
The selection inequality is oriented from false to true as in Assumption 1. -/
theorem identify_from_observed (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Bool)
    (Y Ystar Dstar : Ω → ℝ) (y : ℝ) (agree : (selected Dstar).EqOn Y Ystar)
    (L : CellLGR P Z Ystar Dstar y) {m r : ℝ}
    (outcome_exclusion : ∀ z, L.outcome z = m)
    (sorting_exclusion : ∀ z, L.sorting z = r) (interior : |r| < 1)
    (relevance : cond P (selected Dstar) (cell Z false) < cond P (selected Dstar) (cell Z true)) :
    let p := fun z => cond P (selected Dstar) (cell Z z)
    let q := subcdf P Z (selected Dstar) Y y
    (∀ z, normalScore (p z) = L.cutoff z) ∧
    (∀ z, Phi2 m (normalScore (p z)) r = q z) ∧
    (∀ M R : ℝ, |R| < 1 → (∀ z, Phi2 M (normalScore (p z)) R = q z) → M = m ∧ R = r) := by
  dsimp only
  have hcut := fun z => recover_cutoff (L.selection_marginal z)
  have hord : L.cutoff false < L.cutoff true := phi_strictMono.lt_iff_lt.mp
    (by simpa only [L.selection_marginal] using relevance)
  have eqz (z) : Phi2 m (L.cutoff z) r = subcdf P Z (selected Dstar) Y y z := by
    rw [observed_eq_latent P Z agree, ← outcome_exclusion z, ← sorting_exclusion z]
    exact L.joint z
  refine ⟨hcut,fun z => (hcut z) ▸ eqz z,?_⟩
  intro M R hR hrep
  simp only [hcut] at hrep
  exact identify hR interior hord ((hrep false).trans (eqz false).symm)
    ((hrep true).trans (eqz true).symm)


/-- Assumption 1 ensures positive-mass instrument cells, positive selection
in each cell, and the observed-data identification conclusion simultaneously. -/
theorem identify_under_assumption_one (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) (Y Ystar Dstar : Ω → ℝ)
    (hDstar : Measurable Dstar) (y : ℝ) (agree : (selected Dstar).EqOn Y Ystar)
    (L : CellLGR P Z Ystar Dstar y) {m r : ℝ}
    (nondeg : P.real (selected Dstar) ∈ Ioo (0 : ℝ) 1)
    (both_selected : cond P (cell Z true) (selected Dstar) ∈ Ioo (0 : ℝ) 1)
    (relevance : cond P (selected Dstar) (cell Z false) < cond P (selected Dstar) (cell Z true))
    (upper : cond P (selected Dstar) (cell Z true) < 1)
    (outcome_exclusion : ∀ z, L.outcome z = m)
    (sorting_exclusion : ∀ z, L.sorting z = r) (interior : |r| < 1) :
    let p := fun z => cond P (selected Dstar) (cell Z z)
    let q := subcdf P Z (selected Dstar) Y y
    (∀ z, 0 < P.real (cell Z z) ∧ p z ∈ Ioo (0 : ℝ) 1) ∧
    (∀ z, normalScore (p z) = L.cutoff z) ∧
    (∀ z, Phi2 m (normalScore (p z)) r = q z) ∧
    (∀ M R : ℝ, |R| < 1 → (∀ z, Phi2 M (normalScore (p z)) R = q z) → M = m ∧ R = r) := by
  dsimp only
  refine ⟨?_, identify_from_observed P Z Y Ystar Dstar y agree L
    outcome_exclusion sorting_exclusion interior relevance⟩
  have hpos := selected_cells_positive P hZ (hDstar measurableSet_Iic) nondeg.1 both_selected
  intro z
  refine ⟨(hpos z).2.1, (hpos z).2.2, ?_⟩
  cases z
  · exact relevance.trans upper
  · exact upper

/-- On the instrument cell the normal-score selection event and the original
selection event agree, including after intersecting with the outcome event. -/
theorem score_selection_joint (P : Measure Ω) (Z : Ω → Bool) (Ystar Dstar V : Ω → ℝ)
    (ν : Bool → ℝ) (y : ℝ)
    (selection : ∀ᵐ ω ∂P, Dstar ω ≤ 0 ↔ V ω ≤ ν (Z ω)) (z : Bool) :
    subcdf P Z (selected Dstar) Ystar y z =
      cond P ((Ystar ⁻¹' Iic y) ∩ (V ⁻¹' Iic (ν z))) (cell Z z) := by
  unfold subcdf cond
  congr 1
  apply measureReal_congr
  filter_upwards [selection] with ω hω
  change ((Ystar ω ≤ y ∧ Dstar ω ≤ 0) ∧ Z ω = z) =
    ((Ystar ω ≤ y ∧ V ω ≤ ν z) ∧ Z ω = z)
  apply propext
  by_cases hz : Z ω = z
  · simpa only [hz, and_true] using and_congr_right (fun _ => hz ▸ hω)
  · simp [hz]

/-- Sorting exclusion is invariant under the propensity-score representation.
Here the correlation link is evaluated at the common finite outcome score and
cell-specific cutoff, and is injective on the full feasible correlation range. -/
theorem sorting_exclusion_of_link (P : Measure Ω) (Z : Ω → Bool)
    (Ystar Dstar V : Ω → ℝ) (ν : Bool → ℝ) (y : ℝ)
    (C : Bool → ℝ → ℝ) (rho : Bool → ℝ) (tilde : Bool → ℝ → ℝ)
    (selection : ∀ᵐ ω ∂P, Dstar ω ≤ 0 ↔ V ω ≤ ν (Z ω))
    (hr : ∀ z, rho z ∈ Icc (-1 : ℝ) 1) (ht : ∀ z, tilde z (ν z) ∈ Icc (-1 : ℝ) 1)
    (inject : ∀ z, InjOn (C z) (Icc (-1 : ℝ) 1))
    (latent : ∀ z, C z (rho z) = subcdf P Z (selected Dstar) Ystar y z)
    (score : ∀ z, C z (tilde z (ν z)) =
      cond P ((Ystar ⁻¹' Iic y) ∩ (V ⁻¹' Iic (ν z))) (cell Z z)) :
    (∀ z, rho z = tilde z (ν z)) ∧
    ((∃ r : ℝ, ∀ z, rho z = r) ↔ (∃ r : ℝ, ∀ z, tilde z (ν z) = r)) := by
  have he (z) : rho z = tilde z (ν z) := by
    apply inject z (hr z) (ht z)
    rw [latent, score]
    exact score_selection_joint P Z Ystar Dstar V ν y selection z
  exact ⟨he, by simp only [he]⟩

end DRSelection.Observed
