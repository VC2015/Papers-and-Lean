import SelectionCurvature
import SelectionCellTie

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.Model
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Fit
variable {d k : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

theorem selection_unique_of_covariate_predictor (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (mr : Measurable reg) (K : Set (Vec k)) (hK : IsCompact K) (support : ∀ z, reg z ∈ K)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (t : Interval)
    (θ ξ : Vec d) (box : InBox θ)
    (nondeg : Matrix.det (fun i j => populationEntry (P ⊗ₘ κ) A a .selection [Pi.single j 1,Pi.single i 1] reg D Y t θ) ≠ 0)
    (eq : ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ,reg z)).2.1) :
    ξ = θ := by
  apply selection_parameter_of_predictor (P ⊗ₘ κ) A a reg mr K hK support D hD Y hY t θ ξ box nondeg
  have m (u : Vec d) : Measurable (fun z => (indices A a (u,reg z)).2.1) :=
    ((continuous_fst.comp continuous_snd).comp (smooth_indices A a).continuous).measurable.comp
      (measurable_const.prodMk mr)
  apply Measure.ae_compProd_of_ae_ae
    ((measurableSet_eq_fun (m ξ) (m θ)).preimage measurable_fst)
  filter_upwards [eq] with z hz
  exact Filter.Eventually.of_forall fun _ => hz

/-- With correctly specified Gaussian cells, the first-step global maximum
is strict whenever the population selection Hessian at the truth is nonsingular. -/
theorem selection_strict_from_cells (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (mr : Measurable reg) (K : Set (Vec k)) (hK : IsCompact K) (support : ∀ z, reg z ∈ K)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (t : Interval)
    (θ ξ : Vec d) (box : InBox θ)
    (nondeg : Matrix.det (fun i j => populationEntry (P ⊗ₘ κ) A a .selection [Pi.single j 1,Pi.single i 1] reg D Y t θ) ≠ 0)
    (correct : CorrectCells P κ D Y t (fun z => indices A a (θ,reg z))) (ne : ξ ≠ θ) :
    populationEntry (P ⊗ₘ κ) A a .selection [] reg D Y t ξ <
      populationEntry (P ⊗ₘ κ) A a .selection [] reg D Y t θ := by
  apply lt_of_le_of_ne (observed_population_optimal P κ A a .selection reg D hD Y hY t θ correct
    (fun h => (Bool.noConfusion h)) (integrable_observedEntry _ A a .selection [] reg mr K hK support D hD Y hY t) ξ)
  intro tie
  apply ne (selection_unique_of_covariate_predictor P κ A a reg mr K hK support D hD Y hY t θ ξ box nondeg _)
  exact selection_predictor_ae_of_tied P κ A a reg mr K hK support D hD Y hY t θ ξ correct tie

end DRSelection.Fit
