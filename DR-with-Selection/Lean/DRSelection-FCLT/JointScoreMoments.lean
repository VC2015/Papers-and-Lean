import InferenceAlgebra
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
Score moments under an actual joint law of covariates and a three-valued
observation. Cells 0, 1, and 2 denote selected below the threshold,
selected above it, and unselected. The Markov kernel is the conditional
cell law given the full vector of covariates.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace DRSelection.Inference

variable {Z : Type*} [MeasurableSpace Z]

/-- The joint observation law is the composition-product of the covariate
law and the conditional three-cell kernel. This identity evaluates an
arbitrary integrable joint moment by its actual cell probabilities. -/
theorem integrate_three_cells (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel Z (Fin 3)) [IsMarkovKernel κ] (p q : Z → ℝ)
    (masses : ∀ᵐ z ∂μ, (κ z).real {0} = q z ∧ (κ z).real {1} = p z - q z ∧
        (κ z).real {2} = 1 - p z)
    (f : Z × Fin 3 → ℝ) (hf : Integrable f (μ ⊗ₘ κ)) :
    (∫ x, f x ∂(μ ⊗ₘ κ)) =
        ∫ z, q z * f (z,0) + (p z - q z) * f (z,1) + (1-p z) * f (z,2) ∂μ := by
  rw [Measure.integral_compProd hf]
  apply integral_congr_ae
  filter_upwards [masses] with z hz
  rcases hz with ⟨h₀,h₁,h₂⟩
  rw [integral_fintype _ .of_finite, Fin.sum_univ_three]
  simp only [h₀,h₁,h₂, smul_eq_mul]

/-- The first-step score depends only on the selection indicator and the
covariates. Coefficient c includes the normalized second-step kernel
derivative and its covariate coordinate. The cross score matrix in (E.28)
thus vanishes entry by entry. -/
theorem joint_cross_score_zero (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel Z (Fin 3)) [IsMarkovKernel κ] (p q : Z → ℝ)
    (masses : ∀ᵐ z ∂μ, (κ z).real {0} = q z ∧ (κ z).real {1} = p z - q z ∧
        (κ z).real {2} = 1 - p z)
    (selected unselected c : Z → ℝ)
    (f : Z × Fin 3 → ℝ)
    (cells : ∀ z, f (z,0) = selected z * ((q z-p z)*c z) ∧
        f (z,1) = selected z * (q z*c z) ∧ f (z,2) = unselected z * 0)
    (hf : Integrable f (μ ⊗ₘ κ)) :
    (∫ x, f x ∂(μ ⊗ₘ κ)) = 0 := by
  rw [integrate_three_cells μ κ p q masses f hf]
  calc
    _ = ∫ _ : Z, (0:ℝ) ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      rcases cells z with ⟨h₀,h₁,h₂⟩
      dsimp only
      rw [h₀,h₁,h₂]
      ring
    _ = 0 := by simp

/-- Integrating the Bernoulli first-score product over the joint law gives
the first-step information matrix, coordinate by coordinate. The two
selected cells have the same first score. -/
theorem joint_first_information (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel Z (Fin 3)) [IsMarkovKernel κ] (p q : Z → ℝ)
    (masses : ∀ᵐ z ∂μ, (κ z).real {0} = q z ∧ (κ z).real {1} = p z - q z ∧
        (κ z).real {2} = 1 - p z)
    (interior : ∀ᵐ z ∂μ, 0 < p z ∧ p z < 1) (gj gk : Z → ℝ)
    (f : Z × Fin 3 → ℝ)
    (cells : ∀ z, f (z,0) = (gj z/p z)*(gk z/p z) ∧
        f (z,1) = (gj z/p z)*(gk z/p z) ∧
        f (z,2) = (-gj z/(1-p z))*(-gk z/(1-p z)))
    (hf : Integrable f (μ ⊗ₘ κ)) :
    (∫ x, f x ∂(μ ⊗ₘ κ)) = ∫ z, gj z*gk z/(p z*(1-p z)) ∂μ := by
  rw [integrate_three_cells μ κ p q masses f hf]
  apply integral_congr_ae
  filter_upwards [interior] with z hz
  rcases cells z with ⟨h₀,h₁,h₂⟩
  rw [h₀,h₁,h₂, ← conditional_information (p z) (gj z) (gk z) hz.1 hz.2]
  ring

/-- Substitute the entrywise joint information and cross-moment integrals
in the two-threshold sandwich. The common observation law may, for example, encode two nested wage
thresholds for selected observations and the unselected outcome. The
input arrays record contributions to the first information and the two
cross moments; the remaining lower-right block M is unrestricted. -/
theorem sandwich_of_joint_moments
    {Ω P Q : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [Fintype P] [Fintype Q] [DecidableEq P]
    (first : Ω → P → ℝ) (sy st : Ω → Q → ℝ)
    (H₁ K₁ : Matrix P P ℝ) (Cy Ct : Matrix Q P ℝ)
    (Ky Kt : Matrix Q Q ℝ) (hInv : H₁ * K₁ = 1)
    (hSym₁ : K₁.transpose = K₁) (hSymt : Kt.transpose = Kt)
    (hFirst : ∀ i j, (∫ x, first x i * first x j ∂ν) = -H₁ i j)
    (hy : ∀ i j, (∫ x, first x i * sy x j ∂ν) = 0)
    (ht : ∀ i j, (∫ x, first x i * st x j ∂ν) = 0) :
    let C : Matrix (P ⊕ Q) (P ⊕ Q) ℝ := fun i j =>
      ∫ x, Sum.elim (first x) (sy x) i * Sum.elim (first x) (st x) j ∂ν
    let M : Matrix Q Q ℝ := fun i j => ∫ x, sy x i * st x j ∂ν
    ((Matrix.fromBlocks K₁ 0 (-(Ky * Cy * K₁)) Ky) * C *
      (Matrix.fromBlocks K₁ 0 (-(Kt * Ct * K₁)) Kt).transpose).toBlocks₂₂
       = Ky * (M - Cy * K₁ * Ct.transpose) * Kt := by
  intro C M
  have hC : C = Matrix.fromBlocks (-H₁) 0 0 M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact hFirst i j
    · exact ht i j
    · change (∫ x, sy x i * first x j ∂ν) = 0
      simpa only [mul_comm] using hy j i
    · rfl
  rw [hC]
  exact second_step_covariance H₁ K₁ Cy Ct Ky Kt M hInv hSym₁ hSymt

end DRSelection.Inference
