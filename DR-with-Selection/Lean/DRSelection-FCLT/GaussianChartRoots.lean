import IdentifiedLikelihoodFit
import GaussianStackedFit

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.StochasticZ DRSelection.Model
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Fit
variable {r q k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

/-- Correct observed cell probabilities, the first-stage information
matrix, and identification of the joint population score suffice for the
joint roots and consistency needed in the two-step limit theorem. -/
theorem gaussian_chart_roots_from_design (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel Z W) [IsMarkovKernel κ]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ (P ⊗ₘ κ) X D Y)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0)
    (π : Vec r) (θ : Interval → Vec q) (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (hk₁ : IsCompact K₁) (box₁ : ∀ x ∈ K₁, InBox x) (in₁ : π ∈ interior K₁)
    (hk₂ : IsCompact K₂) (box₂ : ∀ x ∈ K₂, InBox x) (in₂ : ∀ t, θ t ∈ interior K₂)
    (t₀ : Interval) (h₁ : Matrix.det (fun i j => populationEntry (P ⊗ₘ κ) (selectionDesign r q A) a .selection
      [Pi.single j 1,Pi.single i 1] reg D Y t₀ π) ≠ 0)
    (cells : ∀ t : Interval, CorrectCells P κ D Y t (fun z => indices A a (Fin.append π (θ t),reg z)))
    (unique : ∀ t x, x ∈ chartSet K₁ K₂ → (∀ i, populationEntry (P ⊗ₘ κ) A a (chartStage r q i)
      [Pi.single i 1] reg D Y t x = 0) → x = Fin.append π (θ t))
    (πhat : ℕ × O → Vec r) (fit : ℕ × O → Interval → Vec q)
    (admissible : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      πhat p ∈ K₁ ∧ ∀ t, fit p t ∈ K₂)
    (opt₁ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      IsMaxOn (empiricalEntry (selectionDesign r q A) a .selection [] reg D Y X p ⟨0,by norm_num⟩) K₁ (πhat p))
    (opt₂ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      ∀ t, IsMaxOn (fun v => empiricalEntry A a .outcome [] reg D Y X p t (Fin.append (πhat p) v)) K₂ (fit p t)) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    let truth := fun t => Fin.append π (θ t)
    let fitted := fun p t => Fin.append (πhat p) (fit p t)
    IsCompact (chartSet K₁ K₂) ∧ (∀ x ∈ chartSet K₁ K₂, InBox x) ∧
      (∀ t, truth t ∈ chartSet K₁ K₂) ∧ (∀ᶠ p in l, ∀ t, fitted p t ∈ chartSet K₁ K₂) ∧
      (∀ t i, populationEntry (P ⊗ₘ κ) A a (chartStage r q i) [Pi.single i 1] reg D Y t (truth t) = 0) ∧
      (∀ᶠ p in l, ∀ t i, empiricalEntry A a (chartStage r q i) [Pi.single i 1] reg D Y X p t (fitted p t) = 0) ∧
      Continuous θ ∧ TendstoUniformly fitted truth l := by
  have pr : ∀ᵐ z ∂P, (κ z).real D = probability .selected (indices (selectionDesign r q A) a (π,reg z)) := by
    filter_upwards [cells t₀] with z h
    rw [h.1]
    change DRSelection.Gaussian.Phi (predictor A a 1 (Fin.append π (θ t₀),reg z)) = _
    rw [selection_predictor_chart A a hz,firstCoordinates_append]
    rfl
  have id₁ := selection_identified_maximum P κ (selectionDesign r q A) a reg mr S hS supp D data.hD Y data.hY
    π K₁ hk₁ box₁ in₁ t₀ h₁ pr
  have first (t : Interval) (v : Vec r) :
      populationEntry (P ⊗ₘ κ) (selectionDesign r q A) a .selection [v] reg D Y t π = 0 :=
    population_block_score_zero (P ⊗ₘ κ) (selectionDesign r q A) a .selection reg mr S hS supp
      D data.hD Y data.hY t K₁ π in₁ id id (by intros; rfl) (id₁.max t) v
  have id₂ := outcome_identified_maximum P κ A a reg mr S hS supp D data.hD Y data.hY π θ K₂ hk₂ box₂ in₂ hz cells (by
    intro t x hx row
    have eq := unique t (Fin.append π x) (append_mem_chartSet (interior_subset in₁) hx) (by
      intro i
      induction i using Fin.addCases with
      | left i =>
        rw [chartStage_left]
        unfold populationEntry
        rw [selection_observed_chart A a hz]
        simp only [List.map_cons,List.map_nil,firstCoordinates_single,firstCoordinates_append]
        exact first t (Pi.single i 1)
      | right i =>
        rw [chartStage_right,← zero_append_single i]
        exact row (Pi.single i 1))
    funext i
    simpa only [Fin.append_right] using congrFun eq (Fin.natAdd r i))
  obtain ⟨ct,unif,truthK,fitK,roots⟩ := gaussian_stacked_fit μ (P ⊗ₘ κ) X D Y data reg mr S hS supp A a hz
    π θ K₁ K₂ id₁ id₂ πhat fit admissible opt₁ opt₂
  exact ⟨chartSet_compact hk₁ hk₂,chartSet_box box₁ box₂,truthK,fitK,
    gaussian_chart_center _ reg mr S hS supp D data.hD Y data.hY A a hz π θ K₁ K₂ id₁ id₂,roots,ct,unif⟩

end DRSelection.Fit
