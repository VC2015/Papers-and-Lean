import GenericMLGaussian.VillageScale
import GenericMLGaussian.VillageRow
import GenericMLGaussian.BlockTraining

/-! Finite-row projection and covariance substitution in the village regression. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace GenericML.Village
open MatrixStudentization BlockSandwich BlockPaper
noncomputable section
universe u
local instance {d : ℕ} : Convexity.ConvexSpace ℝ (E d) := Convexity.ConvexSpace.ofModule

namespace Panel
variable {d m : ℕ} {B : ℝ} (p : Panel d m B)
def sampleV (w : p.Ω) : Mat d :=
  sandwich (p.Q,fittedMeat p.K p.U (fun t => p.estimate t-p.shift) w)
def bias (a : E d) := Real.sqrt p.g * inner ℝ a p.shift
def discrepancy (a : E d) := max p.avgSq |p.bias a|
def statistic (a : E d) (w : p.Ω) : ℝ := inner ℝ a (Real.sqrt p.g • p.estimate w)/scale a (p.sampleV w)

theorem fittedScores (i : Fin p.g) (w : p.Ω) :
    p.U i w - toEuclideanCLM (𝕜:=ℝ) (p.K i w) (p.estimate w-p.shift) =
      score (p.x i) (fun t => p.e i w t-inner ℝ (p.x i t) (p.estimate w)) := by
  rw [scoreSub,U,map_sub]
  change p.S i w - _ - (_ - _) = p.S i w - _
  unfold K
  abel

theorem statisticUnits (a : E d) (w : p.Ω) :
    p.statistic a w = inner ℝ a (p.estimate w) / (scale a (p.sampleV w)/Real.sqrt p.g) := by
  simp [statistic,real_inner_smul_right,div_div_eq_mul_div,mul_comm]

end Panel

/-- Projection of the oracle block statistic and substitution of the reported
standard error. This event bound allows the covariance and the coefficient
to be computed from exactly the same observations. -/
theorem scalarRowBound {d : ℕ} {c C : ℝ} (r : Row d c C) (a : E d) (ha : a ≠ 0)
    (B L h : ℝ) (hc : 0 < c) (cond : r.popPair ∈ (conditioned d B c) ×ˢ conditioned d B c)
    (η ε τ : ℝ) (hε : 0 < ε)
    (near : ∀ A : Set (E d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
      |r.P.real ((r.statistic false) ⁻¹' A) - (stdGaussian _).real A| ≤ η)
    (substitute : ∀ y : E d, ‖y‖ ≤ L → ∀ (W : Mat d) (h k : ℝ),
      opSize (W - sandwich r.popPair) < τ → |h| < τ → |k-1| < τ →
      |k*((inner ℝ a y + h)/scale a W) - inner ℝ a y/scale a (sandwich r.popPair)| < ε)
    (bias : |h| < τ) (hτ : 0 < τ) (z : ℝ) :
    |r.P.real {w | (inner ℝ a (Real.sqrt r.g • r.delta w)+h)/scale a (sandwich (r.samplePair w)) < z}
      - normalCDF z| ≤ η + ballGaussianPerimeterConstant d*ε +
        (r.P.real {w | L < Real.sqrt r.g * ‖r.delta w‖} + r.P.real {w | τ ≤ r.covError false w}) := by
  let V := sandwich r.popPair
  let X := fun w => (inner ℝ a (Real.sqrt r.g • r.delta w)+h)/scale a (sandwich (r.samplePair w))
  have hV := sandwich_pd r.popPair (posDef_of_conditioned hc cond.1) (posDef_of_conditioned hc cond.2)
  let v := contrastDirection a V
  have hp := perturbProjection r.P (r.statistic false) near v (contrastDirection_norm a ha V hV) X ε hε z
  apply hp.trans
  apply add_le_add_right
  apply (measureReal_mono (μ:=r.P) ?_).trans (measureReal_union_le _ _)
  intro w hw
  by_cases big : L < Real.sqrt r.g * ‖r.delta w‖
  · exact Or.inl big
  right
  by_contra close
  have small : r.covError false w < τ := lt_of_not_ge close
  have nrm : ‖Real.sqrt r.g • r.delta w‖ ≤ L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_of_not_gt big
  have sub := substitute _ nrm (sandwich (r.samplePair w)) h 1 small bias (by simpa using hτ)
  have iden : inner ℝ v (r.statistic false w) = inner ℝ a (Real.sqrt r.g • r.delta w)/scale a V :=
    projectedWhitening a _ V hV
  change ε ≤ |X w - inner ℝ v (r.statistic false w)| at hw
  rw [iden] at hw
  exact (not_lt_of_ge hw) (by simpa only [one_mul] using sub)

end
end GenericML.Village
