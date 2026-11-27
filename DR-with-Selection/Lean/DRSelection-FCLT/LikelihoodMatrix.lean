import LikelihoodDifferentiation
import MatrixPathMap

/-! For each threshold we may stack arbitrary first- and second-step score
coordinates. Differentiating this vector gives the matrix of actual sample
Hessian and cross-Jacobian entries, acting on coefficient vectors by the same
matrix operator used in the uniform sample expansion. -/
open DRSelection.JointScore DRSelection.FCLT.BracketULLN
open scoped ContDiff
noncomputable section
namespace DRSelection.Model
variable {d k r : ℕ} {Z W Ω : Type*}

theorem smooth_observedEntry (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (y : ℝ) (w : Z × W) : ContDiff ℝ ∞
      (fun t => observedEntry A a s dirs reg D Y y t w) := by
  classical
  have b (i : Fin 3) : ContDiff ℝ ∞ (fun t => likelihoodEntry A a s dirs i (t,reg w.1)) :=
    (smooth_likelihoodEntry A a s dirs i).comp (contDiff_id.prodMk contDiff_const)
  by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
    simp only [observedEntry,ScoreIncrements.score,hd,hy,if_true,if_false] <;> apply b

/-- A differentiable vector of scalar scores has the matrix Jacobian
whose columns are its derivatives in the standard coordinate directions. -/
theorem matrix_of_partials (q : Fin r → Vec d → ℝ) (θ : Vec d) (B : Fin r → Fin d → ℝ)
    (der : ∀ i, HasFDerivAt (q i) (fderiv ℝ (q i) θ) θ)
    (entry : ∀ i j, fderiv ℝ (q i) θ (Pi.single j 1) = B i j) :
    HasFDerivAt (fun t i => q i t) (matrixPathMap B) θ := by
  classical
  apply hasFDerivAt_pi''
  intro i
  convert der i using 1
  ext x
  change matrixPathMap B x i = fderiv ℝ (q i) θ x
  rw [matrixPathMap_apply]
  have expand : x = ∑ j, x j • (Pi.single j (1:ℝ) : Vec d) := by
    ext l
    simp [Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  conv_rhs => rw [expand, map_sum]
  simp only [map_smul,entry,smul_eq_mul,mul_comm]

theorem sample_score_fderiv (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stages : Fin r → Stage) (dirs : Fin r → List (Vec d)) (reg : Z → Vec k)
    (D : Set W) (Y : W → ℝ) (y : ℝ) (θ : Vec d) (X : ℕ → Ω → Z × W) (n : ℕ) (o : Ω) :
    HasFDerivAt (fun t i => average X (observedEntry A a (stages i) (dirs i) reg D Y y t) n o)
      (matrixPathMap (fun i j => average X (observedEntry A a (stages i)
        (Pi.single j (1:ℝ)::dirs i) reg D Y y θ) n o)) θ := by
  classical
  let q := fun i t => average X (observedEntry A a (stages i) (dirs i) reg D Y y t) n o
  let B := fun i j => average X (observedEntry A a (stages i)
    (Pi.single j (1:ℝ)::dirs i) reg D Y y θ) n o
  have smooth (i : Fin r) : ContDiff ℝ ∞ (q i) :=
    (ContDiff.sum fun l _ => smooth_observedEntry A a (stages i) (dirs i) reg D Y y (X l o)).div_const n
  have der (i : Fin r) := ((smooth i).differentiable (by simp) θ).hasFDerivAt
  have entry (i : Fin r) (j : Fin d) : fderiv ℝ (q i) θ (Pi.single j 1) = B i j := by
    let v : Vec d := Pi.single j 1
    have path : HasDerivAt (fun u : ℝ => θ+u • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ)
    have h : HasFDerivAt (q i) (fderiv ℝ (q i) θ) (θ + (0:ℝ) • v) := by simpa using der i
    have p := h.comp_hasDerivAt 0 path
    have m := sample_entry_derivative A a (stages i) (dirs i) reg D Y y θ v X n o 0
    exact p.unique (by simpa only [zero_smul,add_zero] using m)
  exact matrix_of_partials q θ B der entry

end DRSelection.Model
