import GaussianMultiplier

open MeasureTheory ProbabilityTheory
noncomputable section
namespace DRSelection.Inference

/-- The first j weighted observations in the fixed within-bin order. -/
noncomputable def weightedPrefix {Ω : Type*} {n : ℕ} (b : Fin n → ℝ)
    (w : Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, if (i:ℕ) < j then b i * w i ω else 0
end DRSelection.Inference
