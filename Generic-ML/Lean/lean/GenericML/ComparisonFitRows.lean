import GenericML.ComparisonFit
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Specialization of the comparison-fit representation to the observed weighted
rows. A cluster can contain any finite number of rows, including zero. -/
open Finset
open scoped RealInnerProductSpace
namespace GenericML.ComparisonFit
noncomputable section
variable {g : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fromRows (m : Fin g → ℕ) (x : ∀ i, Fin (m i) → E) (y : ∀ i, Fin (m i) → ℝ)
    (b : E) : Fit E g where
  b := b
  K i := ∑ j, (innerSL ℝ (x i j)).smulRight (x i j)
  u i := ∑ j, (y i j - ⟪x i j,b⟫) • x i j

/-- Solving the normal equations reconstructed from the scores gives the
ordinary sample coefficient, for all Grams under the total inverse convention. -/
theorem fromRows_fitted (m : Fin g → ℕ) (x : ∀ i, Fin (m i) → E)
    (y : ∀ i, Fin (m i) → ℝ) (b : E) :
    (fromRows m x y b).fitted =
      (fromRows m x y b).inv ((g:ℝ)⁻¹ • ∑ i, ∑ j, y i j • x i j) := by
  let f := fromRows m x y b
  have block (i) : f.K i b + f.u i = ∑ j, y i j • x i j := by
    simp only [f,fromRows,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      innerSL_apply,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [←add_smul,add_sub_cancel]
  unfold Fit.fitted Fit.gram
  congr 1
  change ((g:ℝ)⁻¹ • (∑ i, f.K i)) b + (g:ℝ)⁻¹ • ∑ i, f.u i = _
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,←smul_add,
    ←sum_add_distrib,block]

/-- The fitted score in a village uses the residuals of the actual sample fit. -/
theorem fromRows_residual (m : Fin g → ℕ) (x : ∀ i, Fin (m i) → E)
    (y : ∀ i, Fin (m i) → ℝ) (b : E) (i : Fin g) :
    (fromRows m x y b).residual i =
      ∑ j, (y i j - ⟪x i j,(fromRows m x y b).fitted⟫) • x i j := by
  unfold Fit.residual
  simp only [fromRows, ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply, ←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [←sub_smul,Fit.shift,inner_sub_right]
  congr 1
  abel

/-- The statistic is the target-centered contrast divided by the estimated
standard error. The divisor in `scale` is √G, as shown by `Fit.scale_formula`. -/
theorem statistic_as_reported (f : Fit E g) (a : E →L[ℝ] ℝ) :
    f.stat a = (a f.fitted-a f.b)/(f.scale a / root g) := by
  simp [Fit.stat, Fit.scaled,Fit.shift, div_div_eq_mul_div, mul_comm]

end
end GenericML.ComparisonFit
