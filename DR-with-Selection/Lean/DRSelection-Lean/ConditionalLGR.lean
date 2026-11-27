import ObservedLaw
import GaussianRepresentation

/-! Construct the correlation in each instrument cell from the conditional
joint and marginal probabilities. The Fréchet bounds are derived from the
underlying events. -/

open MeasureTheory Set
noncomputable section
namespace DRSelection.Observed
open DRSelection.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω]

theorem conditional_bounds (P : Measure Ω) [IsFiniteMeasure P] (A B K : Set Ω)
    (hB : MeasurableSet B) (hK : MeasurableSet K) (hp : 0 < P.real K) :
    let u := cond P A K
    let v := cond P B K
    let w := cond P (A ∩ B) K
    max (u + v - 1) 0 ≤ w ∧ w ≤ min u v := by
  dsimp only [cond]
  have hU : (A ∩ K) ∪ (B ∩ K) ⊆ K := union_subset inter_subset_right inter_subset_right
  have hI : (A ∩ K) ∩ (B ∩ K) = (A ∩ B) ∩ K := by ext x; simp only [mem_inter_iff]; tauto
  have hadd := measureReal_union_add_inter (μ := P) (s := A ∩ K) (hB.inter hK)
  rw [hI] at hadd
  have hle : P.real ((A ∩ K) ∪ (B ∩ K)) ≤ P.real K := measureReal_mono hU
  constructor
  · apply max_le
    · rw [← add_div, sub_le_iff_le_add, ← div_self hp.ne', ← add_div]
      apply (div_le_div_iff_of_pos_right hp).mpr
      linarith
    · exact div_nonneg measureReal_nonneg hp.le
  · apply le_min
    · apply (div_le_div_iff_of_pos_right hp).mpr
      exact measureReal_mono (fun x hx => ⟨hx.1.1,hx.2⟩)
    · apply (div_le_div_iff_of_pos_right hp).mpr
      exact measureReal_mono (fun x hx => ⟨hx.1.2,hx.2⟩)

theorem normalScore_spec {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : Phi (normalScore p) = p :=
  Function.invFun_eq (normal_score_exists hp).exists

/-- Conditional probabilities determine a feasible correlation at each pair
of events whose conditional marginal probabilities are interior. -/
theorem cell_correlation_exists (P : Measure Ω) [IsFiniteMeasure P] (A B K : Set Ω)
    (hB : MeasurableSet B) (hK : MeasurableSet K) (hp : 0 < P.real K)
    (hu : cond P A K ∈ Ioo (0 : ℝ) 1) (hv : cond P B K ∈ Ioo (0 : ℝ) 1) :
    ∃ r ∈ Icc (-1 : ℝ) 1,
      curve (normalScore (cond P A K)) (normalScore (cond P B K)) r = cond P (A ∩ B) K := by
  have h := conditional_bounds P A B K hB hK hp
  obtain ⟨r, hr, _⟩ := Gaussian.existsUnique_correlation
    (normalScore (cond P A K)) (normalScore (cond P B K)) (cond P (A ∩ B) K)
    (by simpa [normalScore_spec hu, normalScore_spec hv,max_comm] using h.1)
    (by simpa [normalScore_spec hu, normalScore_spec hv] using h.2)
  exact ⟨r, hr⟩

/-- Select a correlation using its three scalar probability arguments. -/
private def selectRho (u v w : ℝ) : ℝ := by
  classical
  exact if h : ∃ r ∈ Icc (-1 : ℝ) 1, curve (normalScore u) (normalScore v) r = w
    then h.choose else 0

/-- Choose a feasible correlation using the actual conditional probability of
the joint event. Its value off the interior-margins domain is immaterial. -/
def cellRho (P : Measure Ω) (A B K : Set Ω) : ℝ :=
  selectRho (cond P A K) (cond P B K) (cond P (A ∩ B) K)

theorem cellRho_spec (P : Measure Ω) [IsFiniteMeasure P] (A B K : Set Ω)
    (hB : MeasurableSet B) (hK : MeasurableSet K) (hp : 0 < P.real K)
    (hu : cond P A K ∈ Ioo (0 : ℝ) 1) (hv : cond P B K ∈ Ioo (0 : ℝ) 1) :
    cellRho P A B K ∈ Icc (-1 : ℝ) 1 ∧
    curve (normalScore (cond P A K)) (normalScore (cond P B K)) (cellRho P A B K)
      = cond P (A ∩ B) K := by
  let h := cell_correlation_exists P A B K hB hK hp hu hv
  simpa only [cellRho,selectRho, dif_pos h] using h.choose_spec


/-- Any admissible LGR parameter at an interior threshold equals the
canonical correlation. This also covers perfect correlation. -/
theorem cellRho_unique (P : Measure Ω) [IsFiniteMeasure P] (A B K : Set Ω)
    (hB : MeasurableSet B) (hK : MeasurableSet K) (hp : 0 < P.real K)
    (hu : cond P A K ∈ Ioo (0 : ℝ) 1) (hv : cond P B K ∈ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1)
    (hw : curve (normalScore (cond P A K)) (normalScore (cond P B K)) r = cond P (A ∩ B) K) :
    r = cellRho P A B K := by
  have h := cellRho_spec P A B K hB hK hp hu hv
  exact (curve_strictMonoOn _ _).injOn hr h.1 (hw.trans h.2.symm)

/-- From Assumption 1 to equation (2.9), with no cellwise Gaussian
representation supplied as a premise. At the fixed interior outcome threshold,
outcome exclusion equates each cell's latent outcome CDF to its unconditional
value; sorting exclusion equates the canonical latent correlations. -/
theorem identify_from_latent_events (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) (Y Ystar Dstar : Ω → ℝ)
    (hDstar : Measurable Dstar) (y : ℝ) (agree : (selected Dstar).EqOn Y Ystar)
    (nondeg : P.real (selected Dstar) ∈ Ioo (0 : ℝ) 1)
    (both_selected : cond P (cell Z true) (selected Dstar) ∈ Ioo (0 : ℝ) 1)
    (relevance : cond P (selected Dstar) (cell Z false) < cond P (selected Dstar) (cell Z true))
    (upper : cond P (selected Dstar) (cell Z true) < 1)
    (u_interior : P.real (Ystar ⁻¹' Iic y) ∈ Ioo (0 : ℝ) 1)
    (outcome_exclusion : ∀ z, cond P (Ystar ⁻¹' Iic y) (cell Z z) = P.real (Ystar ⁻¹' Iic y))
    {r : ℝ} (sorting_exclusion : ∀ z, cellRho P (Ystar ⁻¹' Iic y) (selected Dstar) (cell Z z) = r)
    (interior : |r| < 1) :
    let p := fun z => cond P (selected Dstar) (cell Z z)
    let q := subcdf P Z (selected Dstar) Y y
    let m := normalScore (P.real (Ystar ⁻¹' Iic y))
    (∀ z, 0 < P.real (cell Z z) ∧ Phi (normalScore (p z)) = p z) ∧
    Phi m = P.real (Ystar ⁻¹' Iic y) ∧
    (∀ z, Phi2 m (normalScore (p z)) r = q z) ∧
    (∀ M R : ℝ, |R| < 1 → (∀ z, Phi2 M (normalScore (p z)) R = q z) → M = m ∧ R = r) := by
  dsimp only
  let A := Ystar ⁻¹' Iic y
  let D := selected Dstar
  let p := fun z => cond P D (cell Z z)
  have hD : MeasurableSet D := hDstar measurableSet_Iic
  have hpos := selected_cells_positive P hZ hD nondeg.1 both_selected
  have hpin (z) : p z ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨(hpos z).2.2,?_⟩
    cases z
    · exact relevance.trans upper
    · exact upper
  have eqz (z) : Phi2 (normalScore (P.real A)) (normalScore (p z)) r = subcdf P Z D Y y z := by
    have h := (cellRho_spec P A D (cell Z z) hD (hZ (measurableSet_singleton z))
      (hpos z).2.1 ((outcome_exclusion z).symm ▸ u_interior) (hpin z)).2
    rw [outcome_exclusion z, sorting_exclusion z, curve_eq_phi2 _ _ _ interior] at h
    exact h.trans (observed_eq_latent P Z agree y z).symm
  refine ⟨fun z => ⟨(hpos z).2.1,normalScore_spec (hpin z)⟩, normalScore_spec u_interior,eqz,?_⟩
  intro M R hR hrep
  have cuts : normalScore (p false) < normalScore (p true) := by
    apply phi_strictMono.lt_iff_lt.mp
    simpa only [normalScore_spec (hpin false),normalScore_spec (hpin true)] using relevance
  exact identify hR interior cuts ((hrep false).trans (eqz false).symm)
    ((hrep true).trans (eqz true).symm)

/-- Conditioning on a binary cell converts a random cutoff ν(Z) to ν(z). -/
theorem score_selection_marginal (P : Measure Ω) (Z : Ω → Bool) (Dstar V : Ω → ℝ)
    (ν : Bool → ℝ) (selection : ∀ᵐ ω ∂P, Dstar ω ≤ 0 ↔ V ω ≤ ν (Z ω)) (z : Bool) :
    cond P (selected Dstar) (cell Z z) = cond P (V ⁻¹' Iic (ν z)) (cell Z z) := by
  unfold cond
  congr 1
  apply measureReal_congr
  filter_upwards [selection] with ω hω
  change (Dstar ω ≤ 0 ∧ Z ω = z) = (V ω ≤ ν z ∧ Z ω = z)
  apply propext
  by_cases hz : Z ω = z
  · simpa only [hz, and_true] using (hz ▸ hω : Dstar ω ≤ 0 ↔ V ω ≤ ν z)
  · simp [hz]

/-- Under the common selection event the two canonical local correlations
agree at the relevant score cutoff. This works before imposing a common
correlation across z and on the closed correlation domain. -/
theorem sorting_exclusion_iff (P : Measure Ω) (Z : Ω → Bool) (Ystar Dstar V : Ω → ℝ)
    (ν : Bool → ℝ) (y : ℝ)
    (selection : ∀ᵐ ω ∂P, Dstar ω ≤ 0 ↔ V ω ≤ ν (Z ω)) :
    let A := Ystar ⁻¹' Iic y
    let rho := fun z => cellRho P A (selected Dstar) (cell Z z)
    let tilde := fun z v => cellRho P A (V ⁻¹' Iic v) (cell Z z)
    (∀ z, rho z = tilde z (ν z)) ∧
    ((∃ r : ℝ, ∀ z, rho z = r) ↔ (∃ r : ℝ, ∀ z, tilde z (ν z) = r)) := by
  dsimp only
  have he (z) : cellRho P (Ystar ⁻¹' Iic y) (selected Dstar) (cell Z z) =
      cellRho P (Ystar ⁻¹' Iic y) (V ⁻¹' Iic (ν z)) (cell Z z) := by
    have joint := score_selection_joint P Z Ystar Dstar V ν y selection z
    unfold subcdf at joint
    simp only [cellRho,score_selection_marginal P Z Dstar V ν selection z,joint]
  exact ⟨he, by simp only [he]⟩

/-- At the two selection thresholds every admissible Gaussian LGR has
the same local correlation whether selection is described by D* or V.
Here m is the common outcome score, ν the cell selection cutoff, and the
two equation hypotheses are the definitions of the respective LGRs. -/
theorem sorting_exclusion_gaussian (P : Measure Ω) (Z : Ω → Bool)
    (Ystar Dstar V : Ω → ℝ) (ν : Bool → ℝ) (y m : ℝ)
    (rho : Bool → ℝ) (tilde : Bool → ℝ → ℝ)
    (selection : ∀ᵐ ω ∂P, Dstar ω ≤ 0 ↔ V ω ≤ ν (Z ω))
    (hr : ∀ z, rho z ∈ Icc (-1 : ℝ) 1) (ht : ∀ z, tilde z (ν z) ∈ Icc (-1 : ℝ) 1)
    (latent : ∀ z, curve m (ν z) (rho z) = subcdf P Z (selected Dstar) Ystar y z)
    (score : ∀ z, curve m (ν z) (tilde z (ν z)) =
      cond P ((Ystar ⁻¹' Iic y) ∩ (V ⁻¹' Iic (ν z))) (cell Z z)) :
    (∀ z, rho z = tilde z (ν z)) ∧
    ((∃ r : ℝ, ∀ z, rho z = r) ↔ (∃ r : ℝ, ∀ z, tilde z (ν z) = r)) :=
  sorting_exclusion_of_link P Z Ystar Dstar V ν y (fun z => curve m (ν z)) rho tilde
    selection hr ht (fun z => (curve_strictMonoOn m (ν z)).injOn) latent score

end DRSelection.Observed
