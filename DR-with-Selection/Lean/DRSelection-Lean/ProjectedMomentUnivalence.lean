import RectangularUnivalence
import ProjectedMomentJacobian

open Set
open scoped Matrix
noncomputable section
namespace DRSelection.DiscreteInstruments

/-- Lemma A.4, rectangular global identification. Positive principal minors
of the projected moment Jacobian make the projected moment map injective on
the whole parameter rectangle. Every solution of the observed system therefore
coincides with the truth. The number of instrument cells may exceed the number
of parameters. -/
theorem rectangular_identification {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (l u : Fin (d+1) → ℝ) (ordered : l ≤ u)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (smooth : ∀ p ∈ Icc l u, ContDiffAt ℝ 1 (moments v ρ) p)
    (positive : ∀ p ∈ Icc l u, ∀ S : Finset (Fin (d+1)),
      0 < ((B * jacobian v ρ p).submatrix (fun i : S => (i:Fin (d+1))) (fun j : S => (j:Fin (d+1)))).det)
    (p₀ : Fin (d+1) → ℝ) (hp₀ : p₀ ∈ Icc l u) (R : Fin k → ℝ) (truth : moments v ρ p₀ = R) :
    ∀ p ∈ Icc l u, moments v ρ p = R ↔ p = p₀ := by
  apply identification_of_projected_injOn v ρ (Icc l u) B _ p₀ hp₀ R truth
  apply Univalence.rectangular_univalence _ l u ordered
  · intro p hp
    exact B.mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp p (smooth p hp)
  · exact fun p hp => positive_principal_projection v ρ B p
      ((smooth p hp).differentiableAt (by norm_num)) (positive p hp)

/-- The smoothness condition in the rectangular theorem follows directly
from interior continuously differentiable sorting links in every cell. -/
theorem rectangular_identification_of_link {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (l u : Fin (d+1) → ℝ) (ordered : l ≤ u)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (smooth : ∀ p ∈ Icc l u, ∀ i, ContDiffAt ℝ 1 (ρ i) (Fin.tail p))
    (inside : ∀ p ∈ Icc l u, ∀ i, |ρ i (Fin.tail p)| < 1)
    (positive : ∀ p ∈ Icc l u, ∀ S : Finset (Fin (d+1)),
      0 < ((B * jacobian v ρ p).submatrix (fun i : S => (i:Fin (d+1))) (fun j : S => (j:Fin (d+1)))).det)
    (p₀ : Fin (d+1) → ℝ) (hp₀ : p₀ ∈ Icc l u) (R : Fin k → ℝ) (truth : moments v ρ p₀ = R) :
    ∀ p ∈ Icc l u, moments v ρ p = R ↔ p = p₀ :=
  rectangular_identification v ρ l u ordered B
    (fun p hp => smooth_moments_of_link v ρ p (smooth p hp) (inside p hp)) positive p₀ hp₀ R truth

end DRSelection.DiscreteInstruments
