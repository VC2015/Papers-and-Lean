import GaussianMatrixPath

open MeasureTheory ProbabilityTheory Set Matrix
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.IntervalPaths
open scoped Topology Matrix
noncomputable section
namespace DRSelection.JointScore

variable {p q : ℕ}

private noncomputable def stackIndex (p q : ℕ) : (Fin p ⊕ Fin q) ≃ Fin (p+q) := finSumFinEquiv

noncomputable def inverseBlock (K₁ : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin q) (Fin p) ℝ)
    (K : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks K₁ 0 (-(K*C*K₁)) K

/-- The negative inverse score Jacobian has second row (K₂ C K₁, −K₂).
Finite entrywise sums and products define continuous coefficient paths. -/
noncomputable def secondStepCoefficients (K₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ)) :
    Fin q → Fin (p+q) → C(Interval,ℝ) := fun a j =>
  match (stackIndex p q).symm j with
  | Sum.inl b => ∑ v, (∑ u, K a u * C u v) * ContinuousMap.const _ (K₁ v b)
  | Sum.inr b => -K a b

theorem secondStepCoefficients_matrix (K₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ)) (t : Interval) :
    pathMatrix (secondStepCoefficients K₁ C K) t =
      (-(inverseBlock K₁ (pathMatrix C t) (pathMatrix K t))).submatrix Sum.inr (stackIndex p q).symm := by
  ext a b
  cases h : (stackIndex p q).symm b with
  | inl i => simp [pathMatrix,secondStepCoefficients,h,inverseBlock,Matrix.mul_apply,ContinuousMap.sum_apply]
  | inr i => simp [pathMatrix,secondStepCoefficients,h,inverseBlock]

noncomputable def twoStepRawKernel (H₁ : Matrix (Fin p) (Fin p) ℝ)
    (M : Interval → Interval → Matrix (Fin q) (Fin q) ℝ) (s t : Interval) :
    Matrix (Fin (p+q)) (Fin (p+q)) ℝ :=
  (fromBlocks (-H₁) (0 : Matrix (Fin p) (Fin q) ℝ) (0 : Matrix (Fin q) (Fin p) ℝ)
    (M s t)).submatrix (stackIndex p q).symm (stackIndex p q).symm

noncomputable def secondStepKernel (K₁ : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ))
    (K : Fin q → Fin q → C(Interval,ℝ)) (M : Interval → Interval → Matrix (Fin q) (Fin q) ℝ)
    (s t : Interval) : Matrix (Fin q) (Fin q) ℝ :=
  pathMatrix K s * (M s t - pathMatrix C s * K₁ * (pathMatrix C t)ᵀ) * pathMatrix K t

/-- Conditional score orthogonality and the first-step information identity
give block diagonal raw covariance. Substituting those blocks into the
unrestricted Gaussian sandwich yields the threshold kernel in (D.22). -/
theorem secondStepKernel_eq (H₁ K₁ : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (M : Interval → Interval → Matrix (Fin q) (Fin q) ℝ) (hInv : H₁*K₁ = 1)
    (hSym : K₁ᵀ = K₁) (symK : ∀ t, (pathMatrix K t)ᵀ = pathMatrix K t) :
    sandwichKernel (secondStepCoefficients K₁ C K) (twoStepRawKernel H₁ M) = secondStepKernel K₁ C K M := by
  funext s t
  simp only [sandwichKernel,secondStepCoefficients_matrix,twoStepRawKernel,Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  exact second_step_covariance H₁ K₁ (pathMatrix C s) (pathMatrix C t) (pathMatrix K s)
    (pathMatrix K t) (M s t) hInv hSym (symK t)

/-- Transforming the stacked Gaussian score process by the second row of
the negative inverse yields a continuous Gaussian second-step path with
the paper's covariance kernel at every pair of thresholds. -/
theorem secondStep_gaussian_law (ν : Measure (Fin (p+q) → C(Interval,ℝ)))
    (H₁ K₁ : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ))
    (K : Fin q → Fin q → C(Interval,ℝ)) (M : Interval → Interval → Matrix (Fin q) (Fin q) ℝ)
    (law : GaussianKernelLaw ν (twoStepRawKernel H₁ M)) (hInv : H₁*K₁ = 1)
    (hSym : K₁ᵀ = K₁) (symK : ∀ t, (pathMatrix K t)ᵀ = pathMatrix K t) :
    GaussianKernelLaw (ν.map (matrixPathMap (secondStepCoefficients K₁ C K))) (secondStepKernel K₁ C K M) := by
  rw [← secondStepKernel_eq H₁ K₁ C K M hInv hSym symK]
  exact matrix_gaussian_kernel ν _ law _

variable {W : Type*} [MeasurableSpace W]

noncomputable def stackedScores (u : Fin p → W → ℝ) (v : Fin q → Interval → W → ℝ)
    (j : Fin (p+q)) (t : Interval) : W → ℝ :=
  Sum.elim u (fun i => v i t) ((stackIndex p q).symm j)

noncomputable def rawSecondMoment (P : Measure W) (v : Fin q → Interval → W → ℝ)
    (s t : Interval) (i j : Fin q) : ℝ := ∫ z, v i s z * v j t z ∂P

theorem stack_score_kernel (P : Measure W) (u : Fin p → W → ℝ) (v : Fin q → Interval → W → ℝ)
    (H₁ : Matrix (Fin p) (Fin p) ℝ) (mu : ∀ i, (∫ z, u i z ∂P) = 0)
    (mv : ∀ i t, (∫ z, v i t z ∂P) = 0)
    (info : ∀ i j, (∫ z, u i z*u j z ∂P) = -H₁ i j)
    (cross : ∀ i j t, (∫ z, u i z*v j t z ∂P) = 0) :
    scoreKernel P (stackedScores u v) = twoStepRawKernel H₁ (rawSecondMoment P v) := by
  have rev (i j t) : (∫ z, v j t z * u i z ∂P) = 0 := by simpa only [mul_comm] using cross i j t
  funext s t i j
  cases hi : (stackIndex p q).symm i <;> cases hj : (stackIndex p q).symm j <;>
    simp [stackedScores,scoreKernel,twoStepRawKernel,hi,hj,mu,mv,info,cross,rev,rawSecondMoment]

/-- An actual stacked score observation gives the joint target and its
second-step image. The first-stage coordinate is constant in the threshold.
Only its information identity and its one-threshold cross moments enter the
block simplification; the second-stage cross-threshold moment stays arbitrary. -/
theorem twoStep_score_target (P : Measure W) [IsProbabilityMeasure P]
    (u : Fin p → W → ℝ) (v : Fin q → Interval → W → ℝ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i t, Measurable (v i t))
    (lu : ∀ i, MemLp (u i) 2 P) (lv : ∀ i t, MemLp (v i t) 2 P)
    (rate : Fin q → ℝ) (inc : ∀ i (s t : Interval), (∫ z, (v i s z-v i t z)^2 ∂P) ≤ rate i*|s.val-t.val|)
    (H₁ K₁ : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ))
    (K : Fin q → Fin q → C(Interval,ℝ))
    (mu : ∀ i, (∫ z, u i z ∂P) = 0) (mv : ∀ i t, (∫ z, v i t z ∂P) = 0)
    (info : ∀ i j, (∫ z, u i z*u j z ∂P) = -H₁ i j)
    (cross : ∀ i j t, (∫ z, u i z*v j t z ∂P) = 0) (hInv : H₁*K₁ = 1)
    (hSym : K₁ᵀ = K₁) (symK : ∀ t, (pathMatrix K t)ᵀ = pathMatrix K t) :
    let B := secondStepCoefficients K₁ C K
    ∃ ν : ProbabilityMeasure (Fin (p+q) → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin (p+q) → C(Interval,ℝ)))} ∧
      GaussianKernelLaw ν (scoreKernel P (stackedScores u v)) ∧
      IsTightMeasureSet {(ν : Measure (Fin (p+q) → C(Interval,ℝ))).map (matrixPathMap B)} ∧
      GaussianKernelLaw ((ν : Measure (Fin (p+q) → C(Interval,ℝ))).map (matrixPathMap B))
        (secondStepKernel K₁ C K (rawSecondMoment P v)) := by
  intro B
  let S := stackedScores u v
  let R (i : Fin (p+q)) := Sum.elim (fun _ : Fin p => (0:ℝ)) rate ((stackIndex p q).symm i)
  have m i t : Measurable (S i t) := by
    cases hi : (stackIndex p q).symm i <;> simp only [S,stackedScores,hi,Sum.elim_inl,Sum.elim_inr] <;> first | apply hu | apply hv
  have lp i t : MemLp (S i t) 2 P := by
    cases hi : (stackIndex p q).symm i <;> simp only [S,stackedScores,hi,Sum.elim_inl,Sum.elim_inr] <;> first | apply lu | apply lv
  have hr i (s t : Interval) : (∫ z, (S i s z-S i t z)^2 ∂P) ≤ R i*|s.val-t.val| := by
    cases hi : (stackIndex p q).symm i <;> simp [R,S,stackedScores,hi,inc]
  obtain ⟨ν,hT,hG,hT',hG'⟩ := transformed_score_target P S m lp R hr B
  refine ⟨ν,hT,hG,hT',?_⟩
  have hraw := stack_score_kernel P u v H₁ mu mv info cross
  rw [← secondStepKernel_eq H₁ K₁ C K _ hInv hSym symK, ← hraw]
  exact hG'

end DRSelection.JointScore
