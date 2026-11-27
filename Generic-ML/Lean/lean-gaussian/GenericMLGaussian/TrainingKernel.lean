import GenericMLGaussian.ConditionalTraining
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.Prod

/-! Random training creates a probability kernel for the conditional statistic.
Its composition with the training measure is the unconditional distribution. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace GenericML.GaussianOLS
noncomputable section

/-- Apply a training-dependent measurable statistic to its conditional
evaluation-sample kernel, retaining the observed training value. -/
def trainingStatisticKernel {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace E] (κ : Kernel Ω X) (T : Ω × X → E) : Kernel Ω E :=
  (Kernel.id ×ₖ κ).map T

theorem trainingStatistic_markov {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace E] (κ : Kernel Ω X) [IsMarkovKernel κ] {T : Ω × X → E}
    (hT : Measurable T) : IsMarkovKernel (trainingStatisticKernel κ T) :=
  Kernel.IsMarkovKernel.map _ hT

theorem trainingStatistic_real {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace E] (κ : Kernel Ω X) [IsMarkovKernel κ] {T : Ω × X → E}
    (hT : Measurable T) (ω : Ω) {A : Set E} (hA : MeasurableSet A) :
    ((trainingStatisticKernel κ T) ω).real A = (κ ω).real ((fun x => T (ω,x)) ⁻¹' A) := by
  simp only [Measure.real,trainingStatisticKernel,Kernel.map_apply' _ hT ω hA,
    Kernel.id_prod_apply' κ ω (hT hA)]
  rfl

/-- The training mixture is exactly the pushforward of the joint sample law
by the statistic calculated from its training and evaluation observations. -/
theorem trainingStatistic_joint {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : Kernel Ω X) [IsMarkovKernel κ] {T : Ω × X → E} (hT : Measurable T) :
    trainingStatisticKernel κ T ∘ₘ μ = (μ ⊗ₘ κ).map T := by
  ext A hA
  rw [Measure.bind_apply hA (trainingStatisticKernel κ T).aemeasurable,
    Measure.map_apply hT hA,Measure.compProd_apply (hT hA)]
  apply lintegral_congr
  intro t
  rw [trainingStatisticKernel,Kernel.map_apply' _ hT _ hA,Kernel.id_prod_apply' κ _ (hT hA)]

theorem trainingKernelLimit {ι C E : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace E]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : ∀ i, Kernel (Ω i) E) [∀ i, IsMarkovKernel (κ i)]
    (A : C → Set E) (hmA : ∀ R, MeasurableSet (A R))
    (g : C → ℝ) (ref : ∀ R, g R ∈ Icc 0 1)
    (reg : ∀ i, Set (Ω i)) (hm : ∀ i, MeasurableSet (reg i))
    (regular : ∀ q : ℝ, 0 < q → ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ q)
    (row : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ ω ∈ reg i, ∀ R, |(κ i ω).real (A R)-g R| ≤ r)
    (e p : ℝ) (he : 0 < e) (hp : 0 < p) :
    ∀ᶠ i in l,
      (μ i).real {ω | ∃ R, e < |(κ i ω).real (A R)-g R|} ≤ p ∧
      ∀ R, |(κ i ∘ₘ μ i).real (A R)-g R| ≤ e := by
  let K := fun i (ω : Ω i) R => (κ i ω).real (A R)
  have intK : ∀ i R, Integrable (fun ω => K i ω R) (μ i) := by
    intro i R
    apply (integrable_const (1:ℝ)).mono'
    · exact ((κ i).measurable_coe (hmA R)).ennreal_toReal.aestronglyMeasurable
    · exact ae_of_all _ (fun ω => by
        change ‖(κ i ω).real (A R)‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have range : ∀ i ω R, K i ω R ∈ Icc 0 1 :=
    fun _ _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩
  filter_upwards [conditionalTrainingLimit μ reg hm K g intK range ref regular row e p he hp]
    with i h
  refine ⟨h.1,?_⟩
  intro R
  have eq : (∫ ω, K i ω R ∂μ i) = (κ i ∘ₘ μ i).real (A R) := by
    change (∫ ω, ((κ i ω) (A R)).toReal ∂μ i) = ((κ i ∘ₘ μ i) (A R)).toReal
    rw [Measure.bind_apply (hmA R) (κ i).aemeasurable,integral_toReal
      ((κ i).measurable_coe (hmA R)).aemeasurable (ae_of_all _ (fun ω => measure_lt_top _ _))]
  rw [← eq]
  exact h.2 R

end
end GenericML.GaussianOLS
