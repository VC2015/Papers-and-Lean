import GenericMLGaussian.GaussianOLS
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Conditional and joint probabilities after averaging over a random training sample.
An arbitrary filter can encode uniformity over data-generating laws as well as
convergence in sample size. -/
open MeasureTheory Set Filter
namespace GenericML.GaussianOLS
noncomputable section

/-- If the conditional law approximates the reference law on a high-probability
regular training event, the supremum discrepancy converges in outer probability.
The unconditional probabilities converge simultaneously over all test regions. -/
theorem conditionalTrainingLimit {ι C : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (reg : ∀ i, Set (Ω i)) (hm : ∀ i, MeasurableSet (reg i))
    (K : ∀ i, Ω i → C → ℝ) (g : C → ℝ)
    (intK : ∀ i R, Integrable (fun ω => K i ω R) (μ i))
    (range : ∀ i ω R, K i ω R ∈ Icc 0 1) (ref : ∀ R, g R ∈ Icc 0 1)
    (regular : ∀ q : ℝ, 0 < q → ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ q)
    (row : ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ ω ∈ reg i, ∀ R, |K i ω R-g R| ≤ r)
    (e p : ℝ) (he : 0 < e) (hp : 0 < p) :
    ∀ᶠ i in l,
      (μ i).real {ω | ∃ R, e < |K i ω R-g R|} ≤ p ∧
      ∀ R, |(∫ ω, K i ω R ∂μ i)-g R| ≤ e := by
  have he' : 0 < e/2 := by positivity
  filter_upwards [regular p hp, regular (e/2) he', row (e/2) he'] with i rp re good
  constructor
  · exact (conditionalRowFailure (μ i) (K i) g (reg i) e
      (fun ω hω R => (good ω hω R).trans (by linarith))).trans rp
  · intro R
    exact (mixRegularRows (μ i) (fun ω => K i ω R) (g R) (e/2) (reg i) (hm i)
      (intK i R) he'.le (fun ω => range i ω R) (ref R)
      (fun ω hω => good ω hω R)).trans (by linarith)

end
end GenericML.GaussianOLS
