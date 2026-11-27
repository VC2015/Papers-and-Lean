import BlockInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite-dimensional identities underlying (D.22)--(D.24) and the multiplier
proof. The two-step expansion and the functional limit theorems have their
own analytical and probabilistic hypotheses.
-/

open Matrix
open scoped BigOperators Matrix

namespace DRSelection.Inference

section Scores

/-- Conditional on the regressors, let p = P(D=1) and q = P(D=1,I_y=1).
The unselected outcome has zero second-step score. On the two selected
outcomes the score is (q-p)c or qc, respectively. Its cross moment
with any first-step score depending on (D,Z) vanishes coordinatewise. -/
theorem conditional_score_orthogonality (p q firstSelected firstUnselected c : ℝ) :
    q * firstSelected * ((q-p)*c) + (p-q) * firstSelected * (q*c) +
      (1-p) * firstUnselected * 0 = 0 := by ring

/-- Conditional information identity for the Bernoulli selection score.
Here gⱼ is the j-th derivative of p with respect to the first-step
parameter. The right side is the corresponding entry of −H₁. -/
theorem conditional_information (p gj gk : ℝ) (h₀ : 0 < p) (h₁ : p < 1) :
    p * (gj/p) * (gk/p) + (1-p) * (-gj/(1-p)) * (-gk/(1-p))
      = gj*gk/(p*(1-p)) := by
  have hp : p ≠ 0 := ne_of_gt h₀
  have hc : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
  field_simp
  ring

end Scores

section Influence

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- Apply the negative inverse of the stacked score Jacobian to the two
scores and extract the second component, as in (D.24). K₁ and K₂ are
the diagonal inverse blocks in (E.27). -/
theorem second_step_influence (K₁ : Matrix P P ℝ) (C : Matrix Q P ℝ)
    (K₂ : Matrix Q Q ℝ) (s₁ : P → ℝ) (s₂ : Q → ℝ) :
    -(BlockInverse.applyInverse K₁.mulVec C.mulVec K₂.mulVec (s₁,s₂)).2
      = -(K₂ *ᵥ (s₂ - C *ᵥ (K₁ *ᵥ s₁))) := by
  change -(-(K₂ *ᵥ (C *ᵥ (K₁ *ᵥ s₁))) + K₂ *ᵥ s₂) = _
  rw [Matrix.mulVec_sub, sub_eq_add_neg, add_comm]

/-- The Gaussian limit covariance between two thresholds. The raw score
covariance has first block −H₁, second block M, and zero cross blocks,
as in (E.28). The bottom block of the two-sided sandwich gives (D.22);
the result uses symmetry of the inverse Hessians. -/
theorem second_step_covariance [DecidableEq P]
    (H₁ K₁ : Matrix P P ℝ) (Cy Ct : Matrix Q P ℝ)
    (Ky Kt M : Matrix Q Q ℝ) (hInv : H₁ * K₁ = 1)
    (hSym₁ : K₁ᵀ = K₁) (hSymt : Ktᵀ = Kt) :
    ((fromBlocks K₁ 0 (-(Ky * Cy * K₁)) Ky) *
      (fromBlocks (-H₁) (0 : Matrix P Q ℝ) (0 : Matrix Q P ℝ) M) *
      (fromBlocks K₁ 0 (-(Kt * Ct * K₁)) Kt)ᵀ).toBlocks₂₂
       = Ky * (M - Cy * K₁ * Ctᵀ) * Kt := by
  simp only [fromBlocks_transpose, transpose_neg, transpose_mul, hSym₁, hSymt,
    fromBlocks_multiply, toBlocks_fromBlocks₂₂, Matrix.zero_mul, Matrix.mul_zero,
    transpose_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H₁ K₁, hInv, Matrix.one_mul]
  abel

end Influence

section Bootstrap

open MeasureTheory

/-- A linear contrast of the increment in Algorithm 3.2. Here n is the
number of observations and a is the contrast applied to the individual
influence functions, with the data held fixed. -/
noncomputable def increment {n : ℕ} (w a : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, w i * a i

/-- Centering the multipliers has no effect on the update if the influence
values sum to zero, as happens when the estimated score equations are
solved exactly at an interior optimum. -/
theorem centered_increment {n : ℕ} (w a : Fin n → ℝ) (center : ℝ)
    (h : ∑ i, a i = 0) :
    increment (fun i => w i - center) a = increment w a := by
  simp [increment, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h]

/-- For sample values of the stacked scores V and an estimated inverse
Jacobian K, the multiplier update based on the influence functions −KV
equals −K times the weighted score process, including its minus sign. -/
theorem multiplier_update {d : Type*} [Fintype d] {n : ℕ}
    (K : Matrix d d ℝ) (V : Matrix d (Fin n) ℝ) (w : Fin n → ℝ) :
    (n : ℝ)⁻¹ • ((-(K * V)) *ᵥ w) =
      -(K *ᵥ ((n : ℝ)⁻¹ • (V *ᵥ w))) := by
  rw [Matrix.neg_mulVec, smul_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- The normalization in the display of Proof E.4: multiplying the
bootstrap increment by √n changes the weighted score normalization
from 1/n to 1/√n. -/
theorem normalized_multiplier_update {d : Type*} [Fintype d] {n : ℕ}
    (hn : 0 < n) (K : Matrix d d ℝ) (V : Matrix d (Fin n) ℝ) (w : Fin n → ℝ) :
    Real.sqrt n • ((n : ℝ)⁻¹ • ((-(K * V)) *ᵥ w)) =
      -(K *ᵥ ((Real.sqrt n)⁻¹ • (V *ᵥ w))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have h : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    field_simp [ne_of_gt hn', ne_of_gt hs]
  rw [smul_smul, h, Matrix.neg_mulVec, smul_neg, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]

/-- Centered raw multipliers give an increment of conditional mean zero. -/
theorem increment_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (w : Fin n → Ω → ℝ) (a : Fin n → ℝ)
    (hInt : ∀ i, Integrable (w i) μ) (hMean : ∀ i, ∫ x, w i x ∂μ = 0) :
    (∫ x, increment (fun i => w i x) a ∂μ) = 0 := by
  unfold increment
  rw [integral_const_mul, integral_finset_sum]
  · simp [integral_mul_const, hMean]
  · exact fun i _ => (hInt i).mul_const _

/-- Under the conditional multiplier law, the expected product of two
zero-mean increments is the cross product in (D.23). Holding the data fixed
makes a and b deterministic. The identity second moment assumption follows
from independent, centered multipliers of variance one. Gaussianity is
unnecessary for this finite-sample calculation. -/
theorem increment_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (w : Fin n → Ω → ℝ) (a b : Fin n → ℝ)
    (hInt : ∀ i j, Integrable (fun x => w i x * w j x) μ)
    (hMom : ∀ i j, ∫ x, w i x * w j x ∂μ = if i = j then 1 else 0) :
    (∫ x, increment (fun i => w i x) a * increment (fun i => w i x) b ∂μ)
      = (n : ℝ)⁻¹ ^ 2 * ∑ i, a i * b i := by
  let f := fun i j x => (a i * b j) * (w i x * w j x)
  have hf : ∀ i j, Integrable (f i j) μ := fun i j =>
    (hInt i j).const_mul _
  have hexpand (x : Ω) :
      increment (fun i => w i x) a * increment (fun i => w i x) b =
        (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, f i j x := by
    unfold increment
    rw [mul_mul_mul_comm, ← pow_two, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    ring
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finset_sum]
    · simp [f, integral_const_mul, hMom]
    · exact fun j _ => hf i j
  · exact fun i _ => integrable_finset_sum _ (fun j _ => hf i j)

/-- In its covariance form, (D.23) holds entrywise for the two rows a,b.
The data are fixed and μ is the multiplier probability law. -/
theorem increment_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (w : Fin n → Ω → ℝ) (a b : Fin n → ℝ)
    (hInt : ∀ i, Integrable (w i) μ) (hMean : ∀ i, ∫ x, w i x ∂μ = 0)
    (hInt₂ : ∀ i j, Integrable (fun x => w i x * w j x) μ)
    (hMom : ∀ i j, ∫ x, w i x * w j x ∂μ = if i = j then 1 else 0) :
    let A := fun x => increment (fun i => w i x) a
    let B := fun x => increment (fun i => w i x) b
    (∫ x, (A x - ∫ t, A t ∂μ) * (B x - ∫ t, B t ∂μ) ∂μ)
       = (n : ℝ)⁻¹ ^ 2 * ∑ i, a i * b i := by
  dsimp only
  simp only [increment_mean_zero μ w a hInt hMean, increment_mean_zero μ w b hInt hMean,
    sub_zero]
  exact increment_second_moment μ w a b hInt₂ hMom

end Bootstrap

end DRSelection.Inference
