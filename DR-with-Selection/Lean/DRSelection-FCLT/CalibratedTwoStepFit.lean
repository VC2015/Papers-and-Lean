import IdentifiedLikelihoodFit

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.StochasticZ DRSelection.Model
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Fit
variable {r q k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

/-- In the correctly specified Gaussian selection model, first-stage
curvature and second-stage score identification yield joint consistency of
the actual two-step likelihood fit and its two empirical score equations. -/
theorem calibrated_two_step_fit (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ (P ⊗ₘ κ) X D Y)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (A₁ : Fin 3 → Fin k → Fin r → ℝ) (a₁ : Fin 3 → Fin k → ℝ)
    (A₂ : Fin 3 → Fin k → Fin (r+q) → ℝ) (a₂ : Fin 3 → Fin k → ℝ)
    (π : Vec r) (θ : Interval → Vec q) (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (hk₁ : IsCompact K₁) (box₁ : ∀ x ∈ K₁, InBox x) (in₁ : π ∈ interior K₁)
    (hk₂ : IsCompact K₂) (box₂ : ∀ x ∈ K₂, InBox x) (in₂ : ∀ t, θ t ∈ interior K₂)
    (t₀ : Interval) (nondeg : Matrix.det (fun i j => populationEntry (P ⊗ₘ κ) A₁ a₁ .selection
      [Pi.single j 1,Pi.single i 1] reg D Y t₀ π) ≠ 0)
    (propensity : ∀ᵐ z ∂P, (κ z).real D = probability .selected (indices A₁ a₁ (π,reg z)))
    (fixed : ∀ l j, A₂ 1 l (Fin.natAdd r j) = 0)
    (cells : ∀ t : Interval, CorrectCells P κ D Y t (fun z => indices A₂ a₂ (Fin.append π (θ t),reg z)))
    (scoreId : ∀ t x, x ∈ K₂ → (∀ v : Vec q, populationEntry (P ⊗ₘ κ) A₂ a₂ .outcome
      [Fin.append (0 : Vec r) v] reg D Y t (Fin.append π x) = 0) → x = θ t)
    (πhat : ℕ × O → Vec r) (fit : ℕ × O → Interval → Vec q)
    (admissible : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      πhat p ∈ K₁ ∧ ∀ t, fit p t ∈ K₂)
    (opt₁ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      IsMaxOn (empiricalEntry A₁ a₁ .selection [] reg D Y X p ⟨0,by norm_num⟩) K₁ (πhat p))
    (opt₂ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      ∀ t, IsMaxOn (fun v => empiricalEntry A₂ a₂ .outcome [] reg D Y X p t (Fin.append (πhat p) v)) K₂ (fit p t)) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    Continuous θ ∧ TendstoUniformly (fun p t => Fin.append (πhat p) (fit p t)) (fun t => Fin.append π (θ t)) l ∧
      (∀ᶠ p in l, ∀ t, ∀ v : Vec r, empiricalEntry A₁ a₁ .selection [v] reg D Y X p t (πhat p) = 0) ∧
      (∀ᶠ p in l, ∀ t, ∀ v : Vec q, empiricalEntry A₂ a₂ .outcome [Fin.append (0 : Vec r) v]
        reg D Y X p t (Fin.append (πhat p) (fit p t)) = 0) :=
  gaussian_two_step_fit μ (P ⊗ₘ κ) X D Y data reg mr S hS supp A₁ a₁ A₂ a₂ π θ K₁ K₂
    (selection_identified_maximum P κ A₁ a₁ reg mr S hS supp D data.hD Y data.hY π K₁ hk₁ box₁ in₁ t₀ nondeg propensity)
    (outcome_identified_maximum P κ A₂ a₂ reg mr S hS supp D data.hD Y data.hY π θ K₂ hk₂ box₂ in₂ fixed cells scoreId)
    πhat fit admissible opt₁ opt₂

end DRSelection.Fit
