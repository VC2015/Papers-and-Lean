import BlockScoreOperator

open MeasureTheory Filter Set ProbabilityTheory
open DRSelection.JointScore DRSelection.IntervalPaths DRSelection.GaussianDyadic
open DRSelection.OuterWeak DRSelection.StochasticZ
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

noncomputable def values {k : ℕ} (z : Fin k → Path) (t : Time) (i : Fin k) : ℝ := z i t

private theorem values_norm {k : ℕ} (z : Fin k → Path) (t : Time) : ‖values z t‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    ((z i).norm_coe_le_norm t).trans (norm_le_pi_norm z i)

/-- Uniform entrywise convergence on a finite matrix controls its action
in the supremum norm, with a factor equal to the input dimension. -/
theorem matrix_norm_error {r d : ℕ} (B H : Fin d → Fin r → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ i j, |B i j-H i j| ≤ δ) :
    ‖matrixPathMap B - matrixPathMap H‖ ≤ r * δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖matrixPathMap B x i - matrixPathMap H x i‖ ≤ _
  simp only [matrixPathMap_apply,← Finset.sum_sub_distrib,← sub_mul]
  calc _ ≤ ∑ j, ‖(B i j-H i j)*x j‖ := norm_sum_le _ _
       _ ≤ ∑ _ : Fin r, δ*‖x‖ := Finset.sum_le_sum (fun j _ => by
         rw [norm_mul]
         exact mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) hδ)
       _ = _ := by simp [mul_assoc]

/-- Apply Taylor's inequality separately at every threshold, then take the
supremum. This only differentiates the finite-dimensional score equations. -/
theorem pointwise_scaled_score_increment {r d : ℕ} (truth fit : Fin r → Path)
    (c δ : ℝ) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (S R : Fin d → Path) (H : Fin d → Fin r → Path)
    (q : Time → (Fin r → ℝ) → (Fin d → ℝ))
    (B : Time → (Fin r → ℝ) → Fin d → Fin r → ℝ)
    (atTruth : ∀ t, c • q t (values truth t) = values S t)
    (atFit : ∀ t, c • q t (values fit t) = values R t)
    (der : ∀ t x, x ∈ segment ℝ (values truth t) (values fit t) →
      HasFDerivWithinAt (q t) (matrixPathMap (B t x)) (segment ℝ (values truth t) (values fit t)) x)
    (close : ∀ t x, x ∈ segment ℝ (values truth t) (values fit t) →
      ∀ i j, |B t x i j-H i j t| ≤ δ) :
    ‖R-S-matrixPathMap H (c • (fit-truth))‖ ≤ (r*δ)*‖c • (fit-truth)‖ := by
  have hpos : 0 ≤ (r:ℝ)*δ := by positivity
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hpos (norm_nonneg _))).2
  intro i
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hpos (norm_nonneg _))).2
  intro t
  let J := matrixPathMap (fun i j => H i j t)
  have inequality := scaled_score_increment (q t) (values truth t) (values fit t) J
    (fun x => matrixPathMap (B t x)) _ c hc (der t)
    (fun x hx => matrix_norm_error _ _ δ hδ (close t x hx))
  rw [atTruth,atFit] at inequality
  have small := (norm_le_pi_norm (values R t - values S t - J (c • (values fit t - values truth t))) i).trans inequality
  have bound := mul_le_mul_of_nonneg_left (values_norm (c • (fit-truth)) t) hpos
  convert small.trans bound using 1
  change ‖R i t - S i t - matrixPathMap H (c • (fit-truth)) i t‖ =
    ‖R i t-S i t - matrixPathMap (fun i j => H i j t) (c • (values fit t-values truth t)) i‖
  rw [matrixPathMap_bdd_apply,matrixPathMap_apply]
  rfl

end DRSelection.TwoStep
