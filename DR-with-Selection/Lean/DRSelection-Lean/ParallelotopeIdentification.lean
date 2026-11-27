import RectangularUnivalence
import DiscreteInstrumentRank

/-! A nonsingular affine transformation carries a rectangle to a
parallelotope. In the transformed parameter coordinates the moment
Jacobian gains the matrix of the linear part of that transformation
on the right. -/
open Set
noncomputable section
namespace DRSelection.DiscreteInstruments

private noncomputable abbrev Space (d : ℕ) := Fin (d+1) → ℝ

/-- A constant projection of the moment map and an affine change of
parameter coordinates act on opposite sides of the rectangular Jacobian. -/
theorem affine_projected_jacobian {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (L : Space d ≃L[ℝ] Space d) (c x : Space d)
    (diff : DifferentiableAt ℝ (moments v ρ) (c + L x)) :
    LinearMap.toMatrix' (fderiv ℝ (fun z => B.mulVec (moments v ρ (c + L z))) x).toLinearMap =
      B * jacobian v ρ (c+L x) * LinearMap.toMatrix' L.toContinuousLinearMap.toLinearMap := by
  let T := B.mulVecLin.toContinuousLinearMap
  have der := (T.hasFDerivAt.comp (c+L x) diff.hasFDerivAt).comp x
    (L.toContinuousLinearMap.hasFDerivAt.const_add c)
  change HasFDerivAt (fun z => B.mulVec (moments v ρ (c + L z))) _ x at der
  rw [der.fderiv]
  change LinearMap.toMatrix' ((B.mulVecLin.comp (fderiv ℝ (moments v ρ) (c+L x)).toLinearMap).comp
    L.toContinuousLinearMap.toLinearMap) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,← Matrix.toLin'_apply',
    LinearMap.toMatrix'_toLin']
  rfl

/-- Positive principal minors in box coordinates yield global
identification on the corresponding parallelotope in the published
parameters. The projection is fixed across all parameter values. -/
theorem parallelotope_identification {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (B : Matrix (Fin (d+1)) (Fin k) ℝ) (L : Space d ≃L[ℝ] Space d) (c l u : Space d)
    (ordered : l ≤ u)
    (smooth : ∀ x ∈ Icc l u, ContDiffAt ℝ 1 (moments v ρ) (c+L x))
    (principal : ∀ x ∈ Icc l u, ∀ S : Finset (Fin (d+1)), 0 <
      ((B * jacobian v ρ (c+L x) * LinearMap.toMatrix' L.toContinuousLinearMap.toLinearMap).submatrix
        (fun i : S => (i:Fin (d+1))) (fun j : S => (j:Fin (d+1)))).det)
    (p₀ : Space d) (hp₀ : p₀ ∈ (fun z => c + L z) '' Icc l u)
    (R : Fin k → ℝ) (truth : moments v ρ p₀ = R) :
    ∀ p ∈ (fun z => c + L z) '' Icc l u, moments v ρ p = R ↔ p = p₀ := by
  let g := fun z => B.mulVec (moments v ρ (c+L z))
  have sm : ∀ x ∈ Icc l u, ContDiffAt ℝ 1 g x := by
    intro x hx
    let T := B.mulVecLin.toContinuousLinearMap
    exact T.contDiff.contDiffAt.comp x ((smooth x hx).comp x
      (contDiff_const.add L.toContinuousLinearMap.contDiff).contDiffAt)
  have pm : ∀ x ∈ Icc l u, Univalence.PositivePrincipal g x := by
    intro x hx S
    unfold g
    rw [affine_projected_jacobian v ρ B L c x ((smooth x hx).differentiableAt (by norm_num))]
    exact principal x hx S
  have inj := Univalence.rectangular_univalence g l u ordered sm pm
  apply identification_of_projected_injOn v ρ _ B _ p₀ hp₀ R truth
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  exact congrArg (fun z => c+L z) (inj hx hy eq)

end DRSelection.DiscreteInstruments
