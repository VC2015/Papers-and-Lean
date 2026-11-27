import DiscreteInstrumentRank
import RelaxedFiberGeometry
import RectangularNeighborhood

open Set
open scoped Matrix ContDiff
noncomputable section
namespace DRSelection.DiscreteInstruments

/-- The joint Gaussian cell map is smooth in the outcome index and in an
interior sorting correlation. Consequently a continuously differentiable
sorting link gives a continuously differentiable vector of observed moments. -/
theorem smooth_moments_of_link {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (p : Fin (d+1) → ℝ)
    (smooth : ∀ i, ContDiffAt ℝ 1 (ρ i) (Fin.tail p))
    (inside : ∀ i, |ρ i (Fin.tail p)| < 1) : ContDiffAt ℝ 1 (moments v ρ) p := by
  apply contDiffAt_pi.mpr
  intro i
  have coordinates : ContDiff ℝ 1 (fun z : Fin (d+1) → ℝ => Fin.tail z) :=
    contDiff_pi.mpr (fun j => contDiff_apply ℝ ℝ j.succ)
  have cell := (Relaxed.smooth_finite_cell (v i) (p 0) (ρ i (Fin.tail p)) (inside i)).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  change ContDiffAt ℝ 1 ((fun z : ℝ × ℝ => Gaussian.curve z.1 (v i) z.2) ∘
    (fun x : Fin (d+1) → ℝ => (x 0,ρ i (Fin.tail x)))) p
  exact cell.comp p ((contDiff_apply ℝ ℝ 0).contDiffAt.prodMk
    ((smooth i).comp p coordinates.contDiffAt))

/-- The derivative matrix of the projected moments is the fixed projection
times the derivative matrix of the original moments. -/
theorem projected_jacobian {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (p : Fin (d+1) → ℝ)
    (diff : DifferentiableAt ℝ (moments v ρ) p) :
    LinearMap.toMatrix' (fderiv ℝ (fun u => B.mulVec (moments v ρ u)) p).toLinearMap =
      B * jacobian v ρ p := by
  let proj := B.mulVecLin.toContinuousLinearMap
  have dv : HasFDerivAt (fun u => B.mulVec (moments v ρ u))
      (proj.comp (fderiv ℝ (moments v ρ) p)) p := proj.hasFDerivAt.comp p diff.hasFDerivAt
  rw [dv.fderiv]
  change LinearMap.toMatrix' (B.mulVecLin.comp (fderiv ℝ (moments v ρ) p).toLinearMap) = _
  rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rfl

theorem positive_principal_projection {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (p : Fin (d+1) → ℝ)
    (diff : DifferentiableAt ℝ (moments v ρ) p)
    (positive : ∀ S : Finset (Fin (d+1)), 0 < ((B * jacobian v ρ p).submatrix
      (fun i : S => (i:Fin (d+1))) (fun j : S => (j:Fin (d+1)))).det) :
    Univalence.PositivePrincipal (fun u => B.mulVec (moments v ρ u)) p := by
  intro S
  rw [projected_jacobian v ρ B p diff]
  exact positive S
end DRSelection.DiscreteInstruments
