import GenericMLGaussian.PaperJGaussian
import GenericMLGaussian.BlockPairConsistency

/-! Uniform convex-set normal approximation under the primitive conditional
block assumptions. Only feasible studentization requires control of drift. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace GenericML.BlockPaper
noncomputable section
universe u
local instance {d : ℕ} : Convexity.ConvexSpace ℝ (BlockScore.E d) := Convexity.ConvexSpace.ofModule

theorem regularGaussian (d : ℕ) (c C : ℝ) (hd : 0<d) (hc : 0<c) (hC : 0≤C)
    (b : Bool) (e : ℝ) (he : 0<e) :
    ∃ N : ℕ, ∃ η > (0:ℝ), ∀ r : Row.{u} d c C, N ≤ r.g →
      (b = true → r.driftSize < η) → ∀ A : Set (BlockScore.E d), MeasurableSet A →
        Convexity.IsConvexSet ℝ A →
        |r.P.real ((r.statistic b) ⁻¹' A) - (stdGaussian _).real A| ≤ e :=
  modulus (gaussianFromPair b hd hc hC (fun r p hr hp => pairConcentrates b hc hC r p hr hp) e he)

end
end GenericML.BlockPaper
