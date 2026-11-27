import PointwisePathInverse

/-! The first equation does not use second-stage coefficients. With the
first-stage coordinates placed first, its zero off-diagonal block makes
the determinant a product. The second row of the negative inverse is the
second-step influence operator on the entire bounded path space. -/
open Matrix DRSelection.JointScore DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.TwoStep
open scoped Matrix Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.Model
variable {r q : ℕ}

noncomputable def lowerChart (U : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin r) ℝ) (V : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (r+q)) (Fin (r+q)) ℝ :=
  (Matrix.fromBlocks U 0 C V).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem lowerChart_eq {J : Matrix (Fin (r+q)) (Fin (r+q)) ℝ}
    (U : Matrix (Fin r) (Fin r) ℝ)
    (hu : ∀ i j, J (Fin.castAdd q i) (Fin.castAdd q j) = U i j)
    (hz : ∀ i j, J (Fin.castAdd q i) (Fin.natAdd r j) = 0) :
    J = lowerChart U (J.submatrix (Fin.natAdd r) (Fin.castAdd q))
      (J.submatrix (Fin.natAdd r) (Fin.natAdd r)) := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa [lowerChart] using hu i j
    | right j => simpa [lowerChart] using hz i j
  | right i =>
    induction j using Fin.addCases <;> simp [lowerChart]

theorem det_lowerChart (U : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin r) ℝ) (V : Matrix (Fin q) (Fin q) ℝ) :
    (lowerChart U C V).det = U.det * V.det := by
  rw [lowerChart,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₁₂]

theorem inv_lowerChart (U : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin r) ℝ) (V : Matrix (Fin q) (Fin q) ℝ)
    (hU : U.det ≠ 0) (hV : V.det ≠ 0) :
    (lowerChart U C V)⁻¹ =
      (inverseBlock U⁻¹ C V⁻¹).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  apply Matrix.inv_eq_left_inv
  rw [lowerChart,Matrix.submatrix_mul_equiv]
  have eU := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)
  have eV := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV)
  have cross : -(V⁻¹*C*U⁻¹*U) + V⁻¹*C = 0 := by
    rw [Matrix.mul_assoc (V⁻¹*C),eU,Matrix.mul_one,neg_add_cancel]
  rw [inverseBlock,Matrix.fromBlocks_multiply]
  simp [eU,eV,cross,Matrix.fromBlocks_one]

/-- The signed second row of the full inverse field agrees with the operator
on the two score blocks that appears in the second-step expansion. -/
theorem lowerChart_signed_influence (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ))
    (U : Matrix (Fin r) (Fin r) ℝ) (C : Fin q → Fin r → C(Interval,ℝ))
    (V : Fin q → Fin q → C(Interval,ℝ)) (hU : U.det ≠ 0) (hV : ∀ t, (pathMatrix V t).det ≠ 0)
    (decomp : ∀ t, pathMatrix H t = lowerChart U (pathMatrix C t) (pathMatrix V t)) :
    ∃ hH : ∀ t, (pathMatrix H t).det ≠ 0, ∀ z : Fin (r+q) → Path,
      secondBlock (-(embeddedMatrixOp (inversePathField H hH) z)) =
        embeddedMatrixOp (secondStepCoefficients U⁻¹ C (inversePathField V hV)) z ∧
      secondBlock (-(embeddedMatrixOp (inversePathField H hH) z)) =
        -(scoreInverse (embeddedMatrixOp (constantMatrixField U⁻¹))
          (embeddedMatrixOp C) (embeddedMatrixOp (inversePathField V hV)) z).2 := by
  have hH t : (pathMatrix H t).det ≠ 0 := by
    rw [decomp,det_lowerChart]
    exact mul_ne_zero hU (hV t)
  refine ⟨hH,?_⟩
  intro z
  have row (i : Fin q) (j : Fin (r+q)) (t : Interval) :
      secondStepCoefficients U⁻¹ C (inversePathField V hV) i j t =
        -((pathMatrix H t)⁻¹ (Fin.natAdd r i) j) := by
    change pathMatrix (secondStepCoefficients U⁻¹ C (inversePathField V hV)) t i j = _
    rw [secondStepCoefficients_matrix,decomp,inv_lowerChart _ _ _ hU (hV t),pathMatrix_inversePathField]
    change -(inverseBlock U⁻¹ (pathMatrix C t) (pathMatrix V t)⁻¹ (.inr i) (finSumFinEquiv.symm j)) =
      -(inverseBlock U⁻¹ (pathMatrix C t) (pathMatrix V t)⁻¹ (finSumFinEquiv.symm (Fin.natAdd r i)) (finSumFinEquiv.symm j))
    simp
  have block : secondBlock (-(embeddedMatrixOp (inversePathField H hH) z)) =
      embeddedMatrixOp (secondStepCoefficients U⁻¹ C (inversePathField V hV)) z := by
    funext i
    ext t
    change -(embeddedMatrixOp (inversePathField H hH) z (Fin.natAdd r i) t) = _
    rw [congrFun (embeddedMatrixOp_eval _ _ t) (Fin.natAdd r i),congrFun (embeddedMatrixOp_eval _ _ t) i]
    change -(∑ j, ((pathMatrix H t.val)⁻¹ (Fin.natAdd r i) j)*z j t) =
      ∑ j, secondStepCoefficients U⁻¹ C (inversePathField V hV) i j t.val * z j t
    simp [row,Finset.sum_neg_distrib]
  exact ⟨block,block.trans (signed_secondStep_eq _ _ _ z)⟩

end DRSelection.Model
