import GaussianBlockJacobian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Each observed log-likelihood branch is smooth in the coefficient chart.
Schwarz's theorem lets us commute any two outer parameter derivatives;
the observation weights and all averaging operations preserve the identity. -/
open Matrix
open DRSelection.Fit
open scoped ContDiff
noncomputable section
namespace DRSelection.Model
variable {d k r q : ℕ} {Z W : Type*}

/-- Directions need not be coordinate vectors. At every coefficient value the
second derivative of a cell log likelihood is a symmetric bilinear form. -/
theorem likelihoodEntry_swap (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (u v : Vec d) (i : Fin 3) (θ : Vec d) (z : Vec k) :
    likelihoodEntry A a s (u::v::dirs) i (θ,z) = likelihoodEntry A a s (v::u::dirs) i (θ,z) := by
  let f := fun t => likelihoodEntry A a s dirs i (t,z)
  have hf : ContDiff ℝ ∞ f :=
    (smooth_likelihoodEntry A a s dirs i).comp (contDiff_id.prodMk contDiff_const)
  have hdf := (contDiff_infty_iff_fderiv.mp hf).2
  have h₂ := (hdf.differentiable (by simp) θ).hasFDerivAt
  have apply_dir (p w : Vec d) : fderiv ℝ (fun t => fderiv ℝ f t p) θ w =
      fderiv ℝ (fderiv ℝ f) θ w p := by
    have h := h₂.clm_apply (hasFDerivAt_const p θ)
    rw [h.fderiv]
    simp
  change fderiv ℝ (fun t => fderiv ℝ f t v) θ u = fderiv ℝ (fun t => fderiv ℝ f t u) θ v
  rw [apply_dir,apply_dir]
  exact second_derivative_symmetric (fun x => (hf.differentiable (by simp) x).hasFDerivAt) h₂ u v

theorem observedEntry_swap (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (u v : Vec d) (reg : Z → Vec k) (D : Set W)
    (Y : W → ℝ) (t : ℝ) (θ : Vec d) :
    observedEntry A a s (u::v::dirs) reg D Y t θ = observedEntry A a s (v::u::dirs) reg D Y t θ := by
  funext w
  unfold observedEntry ScoreIncrements.score
  split_ifs <;> apply likelihoodEntry_swap

theorem firstMeanHessian_symmetric (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (mean : ((Z × W) → ℝ) → ℝ) (π : Vec r) :
    (firstMeanHessian A a reg D Y mean π)ᵀ = firstMeanHessian A a reg D Y mean π := by
  ext i j
  exact congrArg mean (observedEntry_swap A a .selection [] _ _ reg D Y 0 π)

theorem secondMeanHessian_symmetric (A : Fin 3 → Fin k → Fin (r+q) → ℝ)
    (a : Fin 3 → Fin k → ℝ) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (mean : ((Z × W) → ℝ) → ℝ) (t : ℝ) (x : Vec (r+q)) :
    let H := (chartMeanJacobian A a reg D Y mean t x).submatrix (Fin.natAdd r) (Fin.natAdd r)
    Hᵀ = H := by
  dsimp only
  ext i j
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,chartMeanJacobian,chartStage_right]
  exact congrArg mean (observedEntry_swap A a .outcome [] _ _ reg D Y t x)

end DRSelection.Model
