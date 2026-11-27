import ProjectedMomentJacobian
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The facial conditions in Lemma A.4 use the Euclidean inner product.
The finite-instrument Gaussian moments are written in their original
coordinates. The coordinate equivalence transports their derivative to the
Euclidean linear map represented by exactly the matrix `B * jacobian`. -/
open Set
open scoped Matrix Topology
noncomputable section
namespace DRSelection.DiscreteInstruments

noncomputable abbrev Parameter (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

noncomputable abbrev coordinates (d : ℕ) := EuclideanSpace.equiv (Fin (d+1)) ℝ

/-- Projected observed cell probabilities, with Euclidean parameter and
target coordinates. -/
noncomputable def euclideanMoments {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (x : Parameter d) : Parameter d :=
  (coordinates d).symm (B.mulVec (moments v ρ (coordinates d x)))

/-- The projected parameter Jacobian in the same Euclidean coordinates. -/
noncomputable def euclideanJacobian {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (x : Parameter d) : Parameter d →L[ℝ] Parameter d :=
  (B * jacobian v ρ (coordinates d x)).toEuclideanLin.toContinuousLinearMap

theorem euclideanMoments_smooth {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (x : Parameter d)
    (smooth : ContDiffAt ℝ 1 (moments v ρ) (coordinates d x)) :
    ContDiffAt ℝ 1 (euclideanMoments v ρ B) x := by
  let M := moments v ρ
  let proj := B.mulVecLin.toContinuousLinearMap
  change ContDiffAt ℝ 1 ((coordinates d).symm ∘ proj ∘ M ∘ (coordinates d)) x
  exact (coordinates d).symm.contDiff.contDiffAt.comp x (proj.contDiff.contDiffAt.comp x
    (smooth.comp x (coordinates d).contDiff.contDiffAt))

theorem euclideanMoments_derivative {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (x : Parameter d)
    (diff : DifferentiableAt ℝ (moments v ρ) (coordinates d x)) :
    HasFDerivAt (euclideanMoments v ρ B) (euclideanJacobian v ρ B x) x := by
  let M := moments v ρ
  let N := fun z => B.mulVec (M z)
  let e := coordinates d
  let D := fderiv ℝ N (e x)
  have dN : DifferentiableAt ℝ N (e x) := B.mulVecLin.toContinuousLinearMap.differentiableAt.comp (e x) diff
  have h : HasFDerivAt (euclideanMoments v ρ B)
      (e.symm.toContinuousLinearMap.comp (D.comp e.toContinuousLinearMap)) x :=
    e.symm.hasFDerivAt.comp x (dN.hasFDerivAt.comp x e.hasFDerivAt)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply e.injective
  symm
  change WithLp.equiv 2 _ ((B * jacobian v ρ (e x)).toEuclideanLin u) = D (e u)
  rw [Matrix.piLp_equiv_toEuclideanLin,← projected_jacobian v ρ B (e x) diff,Matrix.toLin'_toMatrix']
  rfl

/-- Identification of the projected map against an interior truth transfers
to the entire unprojected system of observed cell equations. -/
theorem identification_of_euclidean_projection {d k : ℕ} (v : Fin k → ℝ)
    (ρ : Fin k → (Fin d → ℝ) → ℝ) (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (K : Set (Parameter d)) (x₀ : Parameter d)
    (unique : ∀ x ∈ K, euclideanMoments v ρ B x = euclideanMoments v ρ B x₀ → x = x₀)
    (R : Fin k → ℝ) (truth : moments v ρ (coordinates d x₀) = R) :
    ∀ p ∈ coordinates d '' K, moments v ρ p = R ↔ p = coordinates d x₀ := by
  rintro p ⟨x,hx,rfl⟩
  constructor
  · intro h
    apply congrArg (coordinates d)
    exact unique x hx (congrArg (fun z => (coordinates d).symm (B.mulVec z)) (h.trans truth.symm))
  · rintro eq
    simpa only [eq] using truth

end DRSelection.DiscreteInstruments
