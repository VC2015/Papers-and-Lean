import SelectionIdentification

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.Model DRSelection.ScoreIncrements
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Fit
variable {d k r q : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- The selection equation ignores both the wage threshold and the outcome
parameter. This also applies to every successive selection derivative. -/
theorem selection_population_entry_cutoff (P : Measure (Z × W))
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ) (dirs : List (Vec d))
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (s t : Interval) (θ : Vec d) :
    populationEntry P A a .selection dirs reg D Y s θ = populationEntry P A a .selection dirs reg D Y t θ := by
  classical
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro w
  have eq : likelihoodEntry A a .selection dirs 0 = likelihoodEntry A a .selection dirs 1 := by
    unfold likelihoodEntry
    congr 1
  by_cases hd : w.2 ∈ D <;> by_cases hs : Y w.2 ≤ s <;> by_cases ht : Y w.2 ≤ t <;>
    simp [observedEntry,score,hd,hs,ht,eq]

omit [MeasurableSpace Z] [MeasurableSpace W] in
/-- Holding the first block fixed preserves the selection predictor if the
outcome block has zero coefficients in the selection equation's design row. -/
theorem fixed_selection_row (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (zero : ∀ l j, A 1 l (Fin.natAdd r j) = 0) (π : Vec r) (x x' : Vec q) (z : Vec k) :
    (indices A a (Fin.append π x,z)).2.1 = (indices A a (Fin.append π x',z)).2.1 := by
  unfold indices predictor
  simp [Fin.sum_univ_add,zero]

theorem append_along (π : Vec r) (x v : Vec q) (s : ℝ) :
    Fin.append π (x+s • v) = (Fin.append π x) + s • (Fin.append (0 : Vec r) v) := by
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

/-- The observed propensity law and the determinant of the true selection
Hessian imply the unique population maximum required by first-step estimation. -/
theorem selection_identified_maximum (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S)
    (supp : ∀ z, reg z ∈ S) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (θ : Vec d) (K : Set (Vec d)) (hK : IsCompact K) (box : ∀ x ∈ K, InBox x) (hin : θ ∈ interior K)
    (t₀ : Interval) (nondeg : Matrix.det (fun i j => populationEntry (P ⊗ₘ κ) A a .selection
      [Pi.single j 1,Pi.single i 1] reg D Y t₀ θ) ≠ 0)
    (propensity : ∀ᵐ z ∂P, (κ z).real D = probability .selected (indices A a (θ,reg z))) :
    IdentifiedMaximum (populationEntry (P ⊗ₘ κ) A a .selection [] reg D Y) (fun _ => θ) K := by
  have cal (ξ : Vec d) := selection_population_calibration P κ A a reg mr S hS supp D hD Y hY t₀ θ ξ propensity
  have at₀ (t : Interval) (x : Vec d) := selection_population_entry_cutoff (P ⊗ₘ κ) A a [] reg D Y t t₀ x
  refine ⟨hK,box,fun _ => hin,?_,?_⟩
  · intro t x _
    rw [at₀ t x,at₀ t θ]
    exact (cal x).1
  · intro t x _ eq
    rw [at₀ t x,at₀ t θ] at eq
    exact selection_unique_of_covariate_predictor P κ A a reg mr S hS supp D hD Y hY t₀ θ x
      (box _ (interior_subset hin)) nondeg ((cal x).2 eq)

/-- For the restricted second-step optimization the first block stays at its
true value. Conditional likelihood optimality and uniqueness of the outcome
score zero yield the required population identification, including at boundary
candidates. -/
theorem outcome_identified_maximum (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S)
    (supp : ∀ z, reg z ∈ S) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (π : Vec r) (θ : Interval → Vec q) (K : Set (Vec q)) (hK : IsCompact K) (box : ∀ x ∈ K, InBox x)
    (hin : ∀ t, θ t ∈ interior K) (fixed : ∀ l j, A 1 l (Fin.natAdd r j) = 0)
    (correct : ∀ t : Interval, CorrectCells P κ D Y t (fun z => indices A a (Fin.append π (θ t),reg z)))
    (scoreId : ∀ t x, x ∈ K → (∀ v : Vec q, populationEntry (P ⊗ₘ κ) A a .outcome
      [Fin.append (0 : Vec r) v] reg D Y t (Fin.append π x) = 0) → x = θ t) :
    IdentifiedMaximum (fun t x => populationEntry (P ⊗ₘ κ) A a .outcome [] reg D Y t (Fin.append π x)) θ K := by
  let obj (t : Interval) (x : Vec q) := populationEntry (P ⊗ₘ κ) A a .outcome [] reg D Y t (Fin.append π x)
  have globalMax (t : Interval) (x : Vec q) : obj t x ≤ obj t (θ t) := by
    apply observed_population_optimal_at P κ A a .outcome reg D hD Y hY t _ _ (correct t)
      (fun _ => .of_forall (fun z => fixed_selection_row A a fixed π x (θ t) (reg z)))
      (integrable_observedEntry _ A a .outcome [] reg mr S hS supp D hD Y hY t _)
      (integrable_observedEntry _ A a .outcome [] reg mr S hS supp D hD Y hY t _)
  refine ⟨hK,box,hin,fun t x _ => globalMax t x,?_⟩
  intro t x hx tie
  change obj t x = obj t (θ t) at tie
  apply scoreId t x hx
  intro v
  have lc : IsLocalMax (fun s : ℝ => obj t (x+s • v)) 0 := by
    apply Filter.Eventually.of_forall
    intro s
    simpa only [zero_smul,add_zero,tie] using globalMax t (x+s • v)
  apply lc.hasDerivAt_eq_zero
  simpa only [obj,populationEntry,append_along] using
    population_entry_derivative (P ⊗ₘ κ) A a .outcome [] reg mr S hS supp D hD Y hY t (Fin.append π x)
      (Fin.append (0 : Vec r) v)

end DRSelection.Fit
