import TwoStepGaussian
import BlockScoreOperator
import UniformHessianInverse

open Matrix Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.TwoStep
open scoped Matrix Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointScore

/-- Operate on arbitrary bounded score paths with the continuous population
matrix field, embedded coordinatewise into the ambient uniform path space. -/
noncomputable def embeddedMatrixOp {p q : ℕ} (H : Fin q → Fin p → C(Interval,ℝ)) :
    (Fin p → Path) →L[ℝ] (Fin q → Path) :=
  matrixPathMap (fun j i => embed (H j i))

theorem embeddedMatrixOp_eval {p q : ℕ} (H : Fin q → Fin p → C(Interval,ℝ)) (x : Fin p → Path)
    (t : Time) : (fun j => embeddedMatrixOp H x j t) = pathMatrix H t.val *ᵥ (fun i => x i t) :=
  funext fun j => matrixPathMap_bdd_apply _ _ j t

/-- Entrywise continuous population coefficients give a continuous matrix
field for the finite-dimensional product topology. -/
theorem pathMatrix_continuous {q p : ℕ} (H : Fin q → Fin p → C(Interval,ℝ)) : Continuous (pathMatrix H) :=
  continuous_pi fun i => continuous_pi fun j => (H i j).continuous

/-- A nonzero determinant throughout the interval makes the pointwise
inverse continuous. Compactness then supplies bounded entries. -/
noncomputable def inversePathField {d : ℕ} (H : Fin d → Fin d → C(Interval,ℝ))
    (h : ∀ t, (pathMatrix H t).det ≠ 0) : Fin d → Fin d → C(Interval,ℝ) := fun j i =>
  ⟨fun t => (pathMatrix H t)⁻¹ j i, by
    have ci : Continuous fun t => (pathMatrix H t)⁻¹ := by
      apply continuous_iff_continuousAt.mpr
      intro t
      apply ContinuousAt.comp _ (pathMatrix_continuous H).continuousAt
      apply continuousAt_matrix_inv
      convert continuousAt_inv₀ (h t) using 1
      exact funext Ring.inverse_eq_inv
    exact (continuous_apply i).comp ((continuous_apply j).comp ci)⟩

@[simp] theorem pathMatrix_inversePathField {d : ℕ} (H : Fin d → Fin d → C(Interval,ℝ))
    (h : ∀ t, (pathMatrix H t).det ≠ 0) (t : Interval) :
    pathMatrix (inversePathField H h) t = (pathMatrix H t)⁻¹ := rfl

theorem matrixPathMap_inverse_left {d : ℕ} (H : Fin d → Fin d → C(Interval,ℝ))
    (h : ∀ t, (pathMatrix H t).det ≠ 0) :
    Function.LeftInverse (embeddedMatrixOp (inversePathField H h)) (embeddedMatrixOp H) := by
  intro x
  funext j
  ext t
  rw [congrFun (embeddedMatrixOp_eval _ _ t) j, embeddedMatrixOp_eval, pathMatrix_inversePathField,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h _)), Matrix.one_mulVec]

theorem matrixPathMap_inverse_right {d : ℕ} (H : Fin d → Fin d → C(Interval,ℝ))
    (h : ∀ t, (pathMatrix H t).det ≠ 0) :
    Function.RightInverse (embeddedMatrixOp (inversePathField H h)) (embeddedMatrixOp H) := by
  intro x
  funext j
  ext t
  rw [congrFun (embeddedMatrixOp_eval _ _ t) j, embeddedMatrixOp_eval, pathMatrix_inversePathField,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h _)), Matrix.one_mulVec]

noncomputable def constantMatrixField {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) : Fin q → Fin p → C(Interval,ℝ) :=
  fun j i => ContinuousMap.const Interval (M j i)

@[simp] theorem pathMatrix_constant {p q : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (t : Interval) :
    pathMatrix (constantMatrixField M) t = M := rfl

theorem constantMatrixOp_inverse_left {p : ℕ} (H₁ : Matrix (Fin p) (Fin p) ℝ) (h₁ : H₁.det ≠ 0) :
    Function.LeftInverse (embeddedMatrixOp (constantMatrixField H₁⁻¹))
      (embeddedMatrixOp (constantMatrixField H₁)) := by
  have h : ∀ t, (pathMatrix (constantMatrixField H₁) t).det ≠ 0 := fun _ => h₁
  have eq : inversePathField (constantMatrixField H₁) h = constantMatrixField H₁⁻¹ := by
    funext i j
    ext t
    rfl
  rw [← eq]
  exact matrixPathMap_inverse_left _ h

/-- The actual population block inverse is a left inverse of the full
stacked score Jacobian on bounded paths. It applies to discontinuous
fitted paths as well as to continuous population paths. -/
theorem actual_scoreInverse_left {p q : ℕ} (H₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (H₂ : Fin q → Fin q → C(Interval,ℝ))
    (h₁ : H₁.det ≠ 0) (h₂ : ∀ t, (pathMatrix H₂ t).det ≠ 0) :
    Function.LeftInverse
      (scoreInverse (embeddedMatrixOp (constantMatrixField H₁⁻¹))
        (embeddedMatrixOp C) (embeddedMatrixOp (inversePathField H₂ h₂)))
      (scoreJacobian (embeddedMatrixOp (constantMatrixField H₁))
        (embeddedMatrixOp C) (embeddedMatrixOp H₂)) :=
  scoreInverse_left _ _ _ _ _ (constantMatrixOp_inverse_left H₁ h₁) (matrixPathMap_inverse_left H₂ h₂)

private theorem coefficient_left {p q : ℕ} (K₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (i : Fin q) (j : Fin p) (t : Interval) :
    secondStepCoefficients K₁ C K i (Fin.castAdd q j) t = (pathMatrix K t * pathMatrix C t * K₁) i j := by
  change pathMatrix (secondStepCoefficients K₁ C K) t i (Fin.castAdd q j) = _
  rw [secondStepCoefficients_matrix]
  change -(inverseBlock K₁ (pathMatrix C t) (pathMatrix K t) (.inr i) (finSumFinEquiv.symm (Fin.castAdd q j))) = _
  simp [inverseBlock]

private theorem coefficient_right {p q : ℕ} (K₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (i j : Fin q) (t : Interval) :
    secondStepCoefficients K₁ C K i (Fin.natAdd p j) t = -pathMatrix K t i j := by
  change pathMatrix (secondStepCoefficients K₁ C K) t i (Fin.natAdd p j) = _
  rw [secondStepCoefficients_matrix]
  change -(inverseBlock K₁ (pathMatrix C t) (pathMatrix K t) (.inr i) (finSumFinEquiv.symm (Fin.natAdd p j))) = _
  simp [inverseBlock]

/-- The lower component of the negative inverse used in the root expansion
is exactly the signed coefficient operator used for the Gaussian image and
its (D.22) covariance. This is an identity on the full bounded path space. -/
theorem signed_secondStep_eq {p q : ℕ} (K₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (z : Fin (p+q) → Path) :
    embeddedMatrixOp (secondStepCoefficients K₁ C K) z =
      -(scoreInverse (embeddedMatrixOp (constantMatrixField K₁)) (embeddedMatrixOp C) (embeddedMatrixOp K) z).2 := by
  funext j
  ext t
  let a (i : Fin p) := z (Fin.castAdd q i) t
  let b (i : Fin q) := z (Fin.natAdd p i) t
  have lhs : embeddedMatrixOp (secondStepCoefficients K₁ C K) z j t =
      ((pathMatrix K t.val * pathMatrix C t.val * K₁) *ᵥ a) j - (pathMatrix K t.val *ᵥ b) j := by
    rw [congrFun (embeddedMatrixOp_eval _ _ t) j]
    change (∑ i, secondStepCoefficients K₁ C K j i t.val * z i t) = _
    rw [Fin.sum_univ_add]
    simp only [coefficient_left,coefficient_right,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
    rfl
  have rhsVec : (fun i => (secondBlock z - embeddedMatrixOp C
      (embeddedMatrixOp (constantMatrixField K₁) (firstBlock z))) i t) =
      b - pathMatrix C t.val *ᵥ (K₁ *ᵥ a) := by
    funext i
    change b i - embeddedMatrixOp C (embeddedMatrixOp (constantMatrixField K₁) (firstBlock z)) i t = _
    rw [congrFun (embeddedMatrixOp_eval C _ t) i,embeddedMatrixOp_eval,pathMatrix_constant]
    rfl
  change _ = -(embeddedMatrixOp K (secondBlock z - embeddedMatrixOp C
    (embeddedMatrixOp (constantMatrixField K₁) (firstBlock z))) j t)
  rw [lhs,congrFun (embeddedMatrixOp_eval K _ t) j,rhsVec,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Pi.sub_apply,neg_sub]

theorem inversePathField_symmetric {q : ℕ} (H : Fin q → Fin q → C(Interval,ℝ))
    (hn : ∀ t, (pathMatrix H t).det ≠ 0) (hs : ∀ t, (pathMatrix H t)ᵀ = pathMatrix H t)
    (t : Interval) : (pathMatrix (inversePathField H hn) t)ᵀ = pathMatrix (inversePathField H hn) t := by
  rw [pathMatrix_inversePathField, Matrix.transpose_nonsing_inv, hs]

/-- For nonsingular symmetric Hessians, the signed path operator uses their
actual inverses, and the covariance is exactly (D.22). -/
theorem actual_secondStep_gaussian {p q : ℕ} (ν : MeasureTheory.Measure (Fin (p+q) → C(Interval,ℝ)))
    (H₁ : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ)) (H₂ : Fin q → Fin q → C(Interval,ℝ))
    (M : Interval → Interval → Matrix (Fin q) (Fin q) ℝ) (law : GaussianKernelLaw ν (twoStepRawKernel H₁ M))
    (hn₁ : H₁.det ≠ 0) (hn₂ : ∀ t, (pathMatrix H₂ t).det ≠ 0)
    (hs₁ : H₁ᵀ = H₁) (hs₂ : ∀ t, (pathMatrix H₂ t)ᵀ = pathMatrix H₂ t) :
    GaussianKernelLaw (ν.map (matrixPathMap (secondStepCoefficients H₁⁻¹ C (inversePathField H₂ hn₂))))
      (secondStepKernel H₁⁻¹ C (inversePathField H₂ hn₂) M) := by
  apply secondStep_gaussian_law _ _ _ _ _ _ law (Matrix.mul_nonsing_inv H₁ (isUnit_iff_ne_zero.mpr hn₁))
  · rw [Matrix.transpose_nonsing_inv,hs₁]
  · exact inversePathField_symmetric H₂ hn₂ hs₂

end DRSelection.JointScore
