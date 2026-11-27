import EuclideanMomentCoordinates
import PolytopeGlobalUnivalence

open Set
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.DiscreteInstruments

/-- Lemma A.4 on a compact polytope. For each nonempty face, restrict
the projected matrix `B * jacobian` to the tangent space of that face
and project the result back onto the same space. Positivity of the
determinant of each resulting square map identifies the interior truth
in the full system of observed cell equations. -/
theorem polytope_identification {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (V : Finset (Parameter d))
    (smooth : ∀ x ∈ convexHull ℝ (V : Set (Parameter d)), ContDiffAt ℝ 1 (moments v ρ) (coordinates d x))
    (positive : ∀ i : PolytopeNormal.Face V, ∀ x ∈ i.hull, 0 < LinearMap.det
      (i.tangent.orthogonalProjection.toLinearMap.comp
        ((euclideanJacobian v ρ B x).toLinearMap.comp i.tangent.subtype)))
    (x₀ : Parameter d) (hx₀ : x₀ ∈ interior (convexHull ℝ (V : Set (Parameter d))))
    (R : Fin k → ℝ) (truth : moments v ρ (coordinates d x₀) = R) :
    ∀ p ∈ coordinates d '' convexHull ℝ (V : Set (Parameter d)), moments v ρ p = R ↔ p = coordinates d x₀ := by
  apply identification_of_euclidean_projection v ρ B _ x₀ _ R truth
  intro x hx eq
  apply PolytopeNormal.identified_on_polytope V (euclideanMoments v ρ B)
    (fun u hu => euclideanMoments_smooth v ρ B u (smooth u hu)) _ hx₀ hx eq
  intro i u hu
  obtain ⟨n,b,_,eqface⟩ := i.hull_supporting_plane
  have mem : u ∈ convexHull ℝ (V : Set (Parameter d)) := ((eqface ▸ hu) : u ∈ convexHull ℝ (V : Set (Parameter d)) ∩ {q | ⟪n,q⟫_ℝ = b}).1
  rw [(euclideanMoments_derivative v ρ B u ((smooth u mem).differentiableAt (by norm_num))).fderiv]
  exact positive i u hu

end DRSelection.DiscreteInstruments
