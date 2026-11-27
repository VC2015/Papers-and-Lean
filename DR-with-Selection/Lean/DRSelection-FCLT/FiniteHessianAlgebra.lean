import TriangularChartMatrix

/-! In the finite-threshold chart outcome coordinates are ordered by
threshold and then by coefficient. After this reindexing the second-stage
Hessian is block diagonal. Its determinant and inverse act one threshold
at a time. -/
open Matrix DRSelection.Model DRSelection.JointScore
noncomputable section
namespace DRSelection.FiniteThreshold
variable {q n r : ℕ}

private noncomputable def diagonalIndex (n q : ℕ) : Fin (n*q) ≃ Fin q × Fin n :=
  (finProdFinEquiv : Fin n × Fin q ≃ Fin (n*q)).symm.trans (Equiv.prodComm _ _)

noncomputable def thresholdBlocks (V : Fin n → Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (n*q)) (Fin (n*q)) ℝ :=
  (Matrix.blockDiagonal V).submatrix (diagonalIndex n q) (diagonalIndex n q)

theorem thresholdBlocks_apply (V : Fin n → Matrix (Fin q) (Fin q) ℝ) (s t : Fin n) (i j : Fin q) :
    thresholdBlocks V (finProdFinEquiv (s,i)) (finProdFinEquiv (t,j)) = if s=t then V s i j else 0 := by
  simp [thresholdBlocks,diagonalIndex,Matrix.blockDiagonal_apply]

theorem thresholdBlocks_det (V : Fin n → Matrix (Fin q) (Fin q) ℝ) :
    (thresholdBlocks V).det = ∏ t, (V t).det := by
  rw [thresholdBlocks,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]

theorem thresholdBlocks_inv (V : Fin n → Matrix (Fin q) (Fin q) ℝ) (hn : ∀ t, (V t).det ≠ 0) :
    (thresholdBlocks V)⁻¹ = thresholdBlocks (fun t => (V t)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [thresholdBlocks,thresholdBlocks,Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]
  have eq : (fun i => (V i)⁻¹ * V i) = 1 :=
    funext fun i => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn i))
  rw [eq,Matrix.blockDiagonal_one]
  simp

theorem finiteJacobian_inv (U : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin (n*q)) (Fin r) ℝ)
    (V : Fin n → Matrix (Fin q) (Fin q) ℝ) (hu : U.det ≠ 0) (hv : ∀ t, (V t).det ≠ 0) :
    (lowerChart U C (thresholdBlocks V))⁻¹ =
      (inverseBlock U⁻¹ C (thresholdBlocks fun t => (V t)⁻¹)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [inv_lowerChart _ _ _ hu (by rw [thresholdBlocks_det]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)),
    thresholdBlocks_inv V hv]

end DRSelection.FiniteThreshold
