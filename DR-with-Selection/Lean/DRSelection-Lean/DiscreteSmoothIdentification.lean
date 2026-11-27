import EuclideanMomentCoordinates
import SmoothBoundaryIdentification

open Set
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.DiscreteInstruments

/-- Lemma A.4 with boundary tangential restrictions. In the joint outcome
and sorting parameter space, require the projected matrix to have positive
full determinant. At each supporting hyperplane its quadratic form need
only be nonnegative on tangent vectors. For a smooth boundary these
are exactly the tangent hyperplanes at the boundary points. -/
theorem smooth_boundary_identification {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (K : Set (Parameter d)) (compact : IsCompact K) (convex : Convex ℝ K)
    (smooth : ∀ x ∈ K, ContDiffAt ℝ 1 (moments v ρ) (coordinates d x))
    (positive : ∀ x ∈ K, 0 < (euclideanJacobian v ρ B x).det)
    (tangent : ∀ x ∈ K, ∀ (l : Parameter d →L[ℝ] ℝ) (h : Parameter d),
      ‖l‖ = 1 → ‖h‖ = 1 → l h = 0 → (∀ z ∈ K, l z ≤ l x) →
      0 ≤ ⟪h,euclideanJacobian v ρ B x h⟫_ℝ)
    (x₀ : Parameter d) (hx₀ : x₀ ∈ interior K)
    (R : Fin k → ℝ) (truth : moments v ρ (coordinates d x₀) = R) :
    ∀ p ∈ coordinates d '' K, moments v ρ p = R ↔ p = coordinates d x₀ := by
  apply identification_of_euclidean_projection v ρ B K x₀ _ R truth
  intro x hx eq
  have hj (u : Parameter d) (hu : u ∈ K) : fderiv ℝ (euclideanMoments v ρ B) u = euclideanJacobian v ρ B u :=
    (euclideanMoments_derivative v ρ B u ((smooth u hu).differentiableAt (by norm_num))).fderiv
  apply Univalence.smooth_boundary_identification K (euclideanMoments v ρ B) compact convex
    (fun u hu => euclideanMoments_smooth v ρ B u (smooth u hu)) _ _ hx₀ hx eq
  · exact fun u hu => (hj u hu).symm ▸ positive u hu
  · intro u hu
    rw [hj u hu]
    exact tangent u hu

end DRSelection.DiscreteInstruments
