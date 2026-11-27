import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith

/-! A coordinatewise mixture of the columns of a P-matrix and the identity
has positive determinant. At the vertices of the weight cube the determinant
is a principal minor. Between two vertices it is affine in each weight. -/
open Matrix Finset
namespace DRSelection.Univalence
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def ColumnMix (A : Matrix n n ℝ) (v : n → ℝ) : Matrix n n ℝ :=
  fun i j => A i j * v j + if i = j then 1 - v j else 0

private theorem vertex_det (A : Matrix n n ℝ) (v : n → ℝ)
    (h : ∀ j, v j = 0 ∨ v j = 1)
    (pm : ∀ S : Finset n, 0 < (A.submatrix (fun i : S => (i : n)) (fun j : S => (j : n))).det) :
    0 < (ColumnMix A v).det := by
  classical
  let S := Finset.univ.filter (fun j => v j = 1)
  have one_of (j : n) : j ∈ S ↔ v j = 1 := by simp [S]
  have zero_of (j : n) (hj : j ∉ S) : v j = 0 := (h j).resolve_right (hj ∘ (one_of j).mpr)
  have main : (ColumnMix A v).toSquareBlockProp (· ∈ S) =
      A.submatrix (fun i : S => (i : n)) (fun j : S => (j : n)) := by
    ext i j
    change A _ _ * v j + (if (i:n) = j then 1 - v j else 0) = A _ _
    simp [(one_of _).mp j.property]
  have rest : (ColumnMix A v).toSquareBlockProp (fun i => i ∉ S) = 1 := by
    ext i j
    change A _ _ * v j + (if (i:n) = j then 1 - v j else 0) = _
    simp [zero_of _ j.property, Matrix.one_apply, Subtype.ext_iff]
  rw [Matrix.twoBlockTriangular_det' _ (· ∈ S),main,rest,Matrix.det_one,mul_one]
  · have he : Subtype.fintype (fun x : n => x ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
    rw [he]
    exact pm S
  · intro i hi j hj
    have ne : i ≠ j := fun e => hj (e ▸ hi)
    simp [ColumnMix,zero_of j hj,ne]

private theorem split_column (A : Matrix n n ℝ) (v : n → ℝ) (k : n) :
    (ColumnMix A v).det =
      v k * (ColumnMix A (Function.update v k 1)).det +
      (1 - v k) * (ColumnMix A (Function.update v k 0)).det := by
  let M := ColumnMix A v
  let u := fun i => A i k
  let e := fun i : n => if i = k then (1:ℝ) else 0
  have hM : M = M.updateCol k (v k • u + (1-v k) • e) := by
    ext i j
    by_cases h : j=k
    · subst j
      by_cases h' : i=k <;> simp [M,ColumnMix,u,e,h',mul_comm]
    · simp [Matrix.updateCol_ne h]
  have endpoint (t : ℝ) : ColumnMix A (Function.update v k t) =
      M.updateCol k (fun i => A i k * t + if i=k then 1-t else 0) := by
    ext i j
    by_cases h : j=k
    · subst j
      simp [ColumnMix]
    · simp [Matrix.updateCol_ne h, M, ColumnMix,Function.update_of_ne h]
  have h1 : ColumnMix A (Function.update v k 1) = M.updateCol k u := by
    rw [endpoint]; simp [u]
  have h0 : ColumnMix A (Function.update v k 0) = M.updateCol k e := by
    rw [endpoint]; simp [e]
  change M.det = _
  rw [h1,h0,congrArg Matrix.det hM,Matrix.det_updateCol_add,
    Matrix.det_updateCol_smul,Matrix.det_updateCol_smul]

/-- Each column may have a different weight, including zero and one. -/
theorem pos_det_columnMix (A : Matrix n n ℝ)
    (pm : ∀ S : Finset n, 0 < (A.submatrix (fun i : S => (i:n)) (fun j : S => (j:n))).det)
    (v : n → ℝ) (lo : ∀ j, 0 ≤ v j) (hi : ∀ j, v j ≤ 1) :
    0 < (ColumnMix A v).det := by
  classical
  suffices step : ∀ T : Finset n, ∀ w : n → ℝ, (∀ j, 0 ≤ w j) → (∀ j, w j ≤ 1) →
      (∀ j ∉ T, w j = 0 ∨ w j = 1) → 0 < (ColumnMix A w).det by
    exact step univ v lo hi (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty => intro w _ _ h; exact vertex_det A w (fun j => h j (by simp)) pm
  | @insert k T hk ih =>
    intro w h₀ h₁ bits
    have endpoint (t : ℝ) (ht : t=0 ∨ t=1) : 0 < (ColumnMix A (Function.update w k t)).det := by
      apply ih
      · intro j; by_cases hj : j = k
        · subst j; rcases ht with rfl | rfl <;> simp
        · simpa [Function.update_of_ne hj] using h₀ j
      · intro j; by_cases hj : j = k
        · subst j; rcases ht with rfl | rfl <;> simp
        · simpa [Function.update_of_ne hj] using h₁ j
      · intro j hj
        by_cases hjk : j=k
        · subst j; simpa using ht
        · simpa [Function.update_of_ne hjk] using bits j (by simp [hjk,hj])
    have a := endpoint 0 (Or.inl rfl)
    have b := endpoint 1 (Or.inr rfl)
    rw [split_column A w k]
    rcases (h₀ k).eq_or_lt with h | h
    · simpa [← h] using a
    · exact add_pos_of_pos_of_nonneg (mul_pos h b) (mul_nonneg (sub_nonneg.mpr (h₁ k)) a.le)

end DRSelection.Univalence
