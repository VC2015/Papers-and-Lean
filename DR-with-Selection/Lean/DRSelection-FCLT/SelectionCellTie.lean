import ObservedCellOptimality

open Filter Set MeasureTheory ProbabilityTheory Classical
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Model
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {d k : ℕ}

/-- The first stage only observes selection. Conditional expectation of its
two log likelihood contributions therefore uses only the selection propensity. -/
private theorem conditional_selection (Q : Measure W) [IsProbabilityMeasure Q]
    (D : Set W) (hD : MeasurableSet D) (p q : Index) (spec : Q.real D = probability .selected p) :
    let f := fun w => if w ∈ D then logProbability .selected q else logProbability .unselected q
    Integrable f Q ∧ (∫ w, f w ∂Q) = cellExpected .selection p q := by
  intro f
  let g := D.indicator (fun _ => logProbability .selected q)
  let h := Dᶜ.indicator (fun _ => logProbability .unselected q)
  have ig : Integrable g Q := (integrable_const _).indicator hD
  have ih : Integrable h Q := (integrable_const _).indicator hD.compl
  have eq : f = fun w => g w + h w := by
    funext w; by_cases hw : w ∈ D <;> simp [f,g,h,Set.indicator_apply,hw]
  rw [eq]
  refine ⟨ig.add ih,?_⟩
  rw [integral_add ig ih]
  dsimp only [g,h]
  rw [integral_indicator_const _ hD,integral_indicator_const _ hD.compl,smul_eq_mul,smul_eq_mul,
    measureReal_compl hD,measureReal_univ_eq_one,spec]
  have total : probability .below p + probability .above p = probability .selected p := by
    change (Gaussian.Phi p.2.1-upperCell p) + upperCell p = Gaussian.Phi p.2.1
    ring
  simp [cellExpected,contribution,Stage.selection,←add_mul,total]
  exact Or.inl rfl

/-- Global optimality and identification of a tied selection predictor follow
from the correctly specified selection propensity alone. This theorem places
no condition on the conditional distribution of the outcome. -/
theorem selection_population_calibration (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (hm : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S)
    (support : ∀ z, reg z ∈ S) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ)
    (hY : Measurable Y) (y : ℝ) (θ₀ ξ : Vec d)
    (correct : ∀ᵐ z ∂P, (κ z).real D = probability .selected (indices A a (θ₀,reg z))) :
    let objective := fun θ => ∫ w, observedEntry A a .selection [] reg D Y y θ w ∂(P ⊗ₘ κ)
    objective ξ ≤ objective θ₀ ∧ (objective ξ = objective θ₀ → ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1) := by
  intro objective
  let ll := fun θ => observedEntry A a .selection [] reg D Y y θ
  let loss := ll θ₀ - ll ξ
  let gap := fun z => ∫ w, loss (z,w) ∂κ z
  have il (θ) : Integrable (ll θ) (P ⊗ₘ κ) :=
    integrable_observedEntry _ A a .selection [] reg hm S hS support D hD Y hY y θ
  have ii : Integrable loss (P ⊗ₘ κ) := (il _).sub (il _)
  have ig : Integrable gap P := by
    simpa only [gap,Kernel.const_apply,Kernel.prodMkLeft_apply] using
      (Integrable.integral_compProd (κ:=Kernel.const Unit P) (η:=Kernel.prodMkLeft Unit κ) (a:=()) ii)
  have eq : ∀ᵐ z ∂P, gap z =
      cellExpected .selection (indices A a (θ₀,reg z)) (indices A a (θ₀,reg z)) -
      cellExpected .selection (indices A a (θ₀,reg z)) (indices A a (ξ,reg z)) := by
    filter_upwards [correct] with z hz
    let p := indices A a (θ₀,reg z)
    let q := indices A a (ξ,reg z)
    let branch := fun (r : Index) w => if w ∈ D then logProbability .selected r else logProbability .unselected r
    have ia := conditional_selection (κ z) D hD p p hz
    have ib := conditional_selection (κ z) D hD p q hz
    have same (θ : Vec d) (w : W) : ll θ (z,w) = branch (indices A a (θ,reg z)) w := by
      by_cases hd : w ∈ D <;> by_cases hy : Y w ≤ y <;>
        simp [ll,observedEntry,ScoreIncrements.score,hd,hy,branch,likelihoodEntry,parameterEntry,contribution,Stage.selection]
    change (∫ w, ll θ₀ (z,w)-ll ξ (z,w) ∂κ z) = _
    simp_rw [same]
    rw [integral_sub (show Integrable (branch p) (κ z) from ia.1) (show Integrable (branch q) (κ z) from ib.1)]
    exact congrArg₂ (·-·) ia.2 ib.2
  have nn : 0 ≤ᵐ[P] gap := by
    filter_upwards [eq] with z ez
    exact ez ▸ sub_nonneg.mpr (cellExpected_le .selection _ _ (fun h => (Bool.noConfusion h)))
  have integralGap : (∫ z, gap z ∂P) = objective θ₀ - objective ξ := by
    change (∫ z, ∫ w, loss (z,w) ∂κ z ∂P) = _
    rw [← Measure.integral_compProd ii]
    exact integral_sub (il _) (il _)
  refine ⟨sub_nonneg.mp (integralGap ▸ integral_nonneg_of_ae nn),?_⟩
  intro tie
  have zero : (∫ z, gap z ∂P) = 0 := integralGap.trans (sub_eq_zero.mpr tie.symm)
  filter_upwards [eq,(integral_eq_zero_iff_of_nonneg_ae nn ig).mp zero] with z he hz
  apply selection_index_of_cell_tie
  exact (sub_eq_zero.mp (he.symm.trans hz)).symm

/-- Equality of the actual observed first-stage population likelihoods forces
equality of the selection indices for almost every covariate realization. -/
theorem selection_predictor_ae_of_tied (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (hm : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S)
    (support : ∀ z, reg z ∈ S) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ)
    (hY : Measurable Y) (y : ℝ) (θ₀ ξ : Vec d)
    (correct : CorrectCells P κ D Y y (fun z => indices A a (θ₀,reg z)))
    (tie : (∫ w, observedEntry A a .selection [] reg D Y y ξ w ∂(P ⊗ₘ κ)) =
        ∫ w, observedEntry A a .selection [] reg D Y y θ₀ w ∂(P ⊗ₘ κ)) :
    ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1 := by
  exact (selection_population_calibration P κ A a reg hm S hS support D hD Y hY y θ₀ ξ
    (correct.mono (fun _ h => h.1))).2 tie

end DRSelection.Model
