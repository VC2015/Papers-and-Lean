import CellInformation
import LikelihoodDifferentiation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open Filter Set MeasureTheory ProbabilityTheory Classical
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.Model
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {d k : ℕ}

/-- At a fixed regressor value and threshold, the selection model specifies
the probabilities of selection and of selection below the threshold. The
remaining two observation probabilities follow by subtraction. -/
noncomputable def CorrectCells (P : Measure Z) (κ : Kernel Z W) (D : Set W) (Y : W → ℝ)
    (y : ℝ) (truth : Z → Index) : Prop :=
  ∀ᵐ z ∂P, (κ z).real D = probability .selected (truth z) ∧
    (κ z).real (D ∩ Y ⁻¹' Iic y) = probability .below (truth z)

/-- Computing the conditional expectation first retains the actual observed
selection and threshold labels, including the point at the threshold. -/
theorem conditional_entry {W : Type*} [MeasurableSpace W]
    (Q : Measure W) [IsProbabilityMeasure Q] (D : Set W) (hD : MeasurableSet D)
    (Y : W → ℝ) (hY : Measurable Y) (y : ℝ) (truth fit : Index) (s : Stage)
    (sel : Q.real D = probability .selected truth)
    (below : Q.real (D ∩ Y ⁻¹' Iic y) = probability .below truth) :
    let g := fun w => if w ∈ D then (if Y w ≤ y then contribution s 0 fit else contribution s 1 fit)
      else contribution s 2 fit
    Integrable g Q ∧ (∫ w, g w ∂Q) = cellExpected s truth fit := by
  classical
  intro g
  let B := D ∩ Y ⁻¹' Iic y
  have mb : MeasurableSet B := hD.inter (hY measurableSet_Iic)
  have above : Q.real (D \ B) = probability .above truth := by
    rw [measureReal_diff (show B ⊆ D from inter_subset_left) mb,sel,below]
    change DRSelection.Gaussian.Phi truth.2.1 - (DRSelection.Gaussian.Phi truth.2.1 - upperCell truth) = upperCell truth
    ring
  have unselected : Q.real Dᶜ = probability .unselected truth := by
    rw [measureReal_compl hD,measureReal_univ_eq_one,sel]; rfl
  let g₀ := B.indicator (fun _ => contribution s 0 fit)
  let g₁ := (D \ B).indicator (fun _ => contribution s 1 fit)
  let g₂ := Dᶜ.indicator (fun _ => contribution s 2 fit)
  have i₀ : Integrable g₀ Q := (integrable_const _).indicator mb
  have i₁ : Integrable g₁ Q := (integrable_const _).indicator (hD.diff mb)
  have i₂ : Integrable g₂ Q := (integrable_const _).indicator hD.compl
  have eq : g = fun w => (g₀ w+g₁ w)+g₂ w := by
    funext w
    by_cases ds : w ∈ D <;> by_cases hy : Y w ≤ y <;>
      simp [g,g₀,g₁,g₂,B,Set.indicator_apply,ds,hy]
  rw [eq]
  refine ⟨(i₀.add i₁).add i₂,?_⟩
  change (∫ w, (g₀+g₁) w+g₂ w ∂Q) = _
  rw [integral_add (i₀.add i₁) i₂]
  change (∫ w, g₀ w+g₁ w ∂Q) + _ = _
  rw [integral_add i₀ i₁]
  dsimp only [g₀,g₁,g₂]
  rw [
    integral_indicator_const _ mb,integral_indicator_const _ (hD.diff mb),integral_indicator_const _ hD.compl,
    above,unselected,below]
  rfl

/-- The integrated observed log likelihood is globally maximal at the
truth. The outcome stage keeps the selection predictor fixed as its candidate
varies. The conditional law of the observation may depend on the regressors. -/
theorem observed_population_optimal_at (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (reg : Z → Vec k) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ)
    (hY : Measurable Y) (y : ℝ) (θ₀ ξ : Vec d)
    (correct : CorrectCells P κ D Y y (fun z => indices A a (θ₀,reg z)))
    (fixed : s = .outcome → ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1)
    (int₀ : Integrable (observedEntry A a s [] reg D Y y θ₀) (P ⊗ₘ κ))
    (intξ : Integrable (observedEntry A a s [] reg D Y y ξ) (P ⊗ₘ κ)) :
    (∫ w, observedEntry A a s [] reg D Y y ξ w ∂(P ⊗ₘ κ)) ≤
      ∫ w, observedEntry A a s [] reg D Y y θ₀ w ∂(P ⊗ₘ κ) := by
  apply sub_nonneg.mp
  rw [←integral_sub int₀ intξ]
  change 0 ≤ ∫ w, (observedEntry A a s [] reg D Y y θ₀ - observedEntry A a s [] reg D Y y ξ) w ∂(P ⊗ₘ κ)
  rw [Measure.integral_compProd (int₀.sub intξ)]
  apply integral_nonneg_of_ae
  have fix : ∀ᵐ z ∂P, s = .outcome → (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1 := by
    by_cases hs : s = .outcome
    · filter_upwards [fixed hs] with z hz using fun _ => hz
    · exact ae_of_all _ fun _ h => (hs h).elim
  filter_upwards [correct,fix] with z hz hfix
  let p := indices A a (θ₀,reg z)
  let q := indices A a (ξ,reg z)
  have h₀ := conditional_entry (κ z) D hD Y hY y p p s hz.1 hz.2
  have hξ := conditional_entry (κ z) D hD Y hY y p q s hz.1 hz.2
  let branch := fun (r : Index) w => if w ∈ D then (if Y w ≤ y then contribution s 0 r else contribution s 1 r)
      else contribution s 2 r
  change 0 ≤ ∫ w, branch p w-branch q w ∂κ z
  rw [integral_sub (show Integrable (branch p) (κ z) from h₀.1) (show Integrable (branch q) (κ z) from hξ.1)]
  exact sub_nonneg.mpr ((hξ.2).le.trans ((cellExpected_le s p q hfix).trans h₀.2.symm.le))

theorem observed_population_optimal (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (reg : Z → Vec k) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ)
    (hY : Measurable Y) (y : ℝ) (θ₀ : Vec d)
    (correct : CorrectCells P κ D Y y (fun z => indices A a (θ₀,reg z)))
    (fixed : s = .outcome → ∀ ξ, ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1)
    (int : ∀ ξ, Integrable (observedEntry A a s [] reg D Y y ξ) (P ⊗ₘ κ)) (ξ : Vec d) :
    (∫ w, observedEntry A a s [] reg D Y y ξ w ∂(P ⊗ₘ κ)) ≤
      ∫ w, observedEntry A a s [] reg D Y y θ₀ w ∂(P ⊗ₘ κ) :=
  observed_population_optimal_at P κ A a s reg D hD Y hY y θ₀ ξ correct
    (fun hs => fixed hs ξ) (int θ₀) (int ξ)

/-- Every population score direction at the truth has mean zero. This
supplies the first-stage zero used when applying the joint identification
assumption to the second-stage equations at the true selection parameter. -/
theorem observed_truth_score_zero (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (reg : Z → Vec k) (hm : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S)
    (support : ∀ z, reg z ∈ S) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ)
    (hY : Measurable Y) (y : ℝ) (θ₀ : Vec d)
    (correct : CorrectCells P κ D Y y (fun z => indices A a (θ₀,reg z)))
    (fixed : s = .outcome → ∀ ξ, ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1)
    (v : Vec d) : (∫ w, observedEntry A a s [v] reg D Y y θ₀ w ∂(P ⊗ₘ κ)) = 0 := by
  let obj := fun ξ => ∫ w, observedEntry A a s [] reg D Y y ξ w ∂(P ⊗ₘ κ)
  have opt := observed_population_optimal P κ A a s reg D hD Y hY y θ₀ correct fixed
    (integrable_observedEntry (P ⊗ₘ κ) A a s [] reg hm S hS support D hD Y hY y)
  have maxLine : IsLocalMax (fun u : ℝ => obj (θ₀ + u • v)) 0 := by
    apply Filter.Eventually.of_forall
    intro u
    simpa [zero_smul,add_zero,obj] using opt (θ₀+u • v)
  exact maxLine.hasDerivAt_eq_zero
    (population_entry_derivative (P ⊗ₘ κ) A a s [] reg hm S hS support D hD Y hY y θ₀ v)

/-- Under compact regressor support, the population objective and its
directional derivatives are integrable. Thus uniqueness of the expected
score zero within the search set gives a strict population maximum for the
observed likelihood, at the first stage or with selection fixed at stage two. -/
theorem observed_population_strict (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (reg : Z → Vec k) (hm : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S)
    (support : ∀ z, reg z ∈ S) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ)
    (hY : Measurable Y) (y : ℝ) (θ₀ : Vec d) (Θ : Set (Vec d))
    (correct : CorrectCells P κ D Y y (fun z => indices A a (θ₀,reg z)))
    (fixed : s = .outcome → ∀ ξ, ∀ᵐ z ∂P, (indices A a (ξ,reg z)).2.1 = (indices A a (θ₀,reg z)).2.1)
    (identified : ∀ ξ ∈ Θ, (∀ v, (∫ w, observedEntry A a s [v] reg D Y y ξ w ∂(P ⊗ₘ κ)) = 0) → ξ = θ₀) :
    ∀ ξ ∈ Θ, ξ ≠ θ₀ →
      (∫ w, observedEntry A a s [] reg D Y y ξ w ∂(P ⊗ₘ κ)) <
      ∫ w, observedEntry A a s [] reg D Y y θ₀ w ∂(P ⊗ₘ κ) := by
  apply identified_gap_of_global_optimum _ _ Θ θ₀ _ _ identified
  · exact observed_population_optimal P κ A a s reg D hD Y hY y θ₀ correct fixed
      (integrable_observedEntry (P ⊗ₘ κ) A a s [] reg hm S hS support D hD Y hY y)
  · intro ξ _ v
    exact population_entry_derivative (P ⊗ₘ κ) A a s [] reg hm S hS support D hD Y hY y ξ v

end DRSelection.Model
