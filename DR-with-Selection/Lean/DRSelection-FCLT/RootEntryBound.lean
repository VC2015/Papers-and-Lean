import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! The sum of the squared entries of a row of the positive semidefinite
square root is the corresponding diagonal entry of the original matrix.
This bounds the roots of an entrywise convergent sequence in a finite box. -/

open Matrix
open scoped BigOperators
noncomputable section
namespace DRSelection.Inference

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

theorem psd_sqrt_row_sq (h : A.PosSemidef) (i : ι) : ∑ j, (h.sqrt i j)^2 = A i i := by
  have hs (j : ι) : h.sqrt j i = h.sqrt i j := by
    simpa using congrArg (fun B : Matrix ι ι ℝ => B i j) h.posSemidef_sqrt.isHermitian
  calc
    _ = (h.sqrt * h.sqrt) i i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [hs j,pow_two]
    _ = A i i := by rw [h.sqrt_mul_self]

theorem psd_sqrt_entry_le (h : A.PosSemidef) (i j : ι) : |h.sqrt i j| ≤ Real.sqrt (A i i) := by
  have hs : (h.sqrt i j)^2 ≤ A i i := by
    rw [← psd_sqrt_row_sq h i]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (h.sqrt i j)) (Finset.mem_univ j)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs

theorem psd_sqrt_entry_le_box (h : A.PosSemidef) (i j : ι) :
    |h.sqrt i j| ≤ 1 + |A i i| := by
  apply (psd_sqrt_entry_le h i j).trans
  have hpos : 0 ≤ A i i := by rw [← psd_sqrt_row_sq h i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_of_nonneg hpos]
  nlinarith [Real.sq_sqrt hpos,sq_nonneg (Real.sqrt (A i i) - 1)]

end DRSelection.Inference
