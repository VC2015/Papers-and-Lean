import HalfspaceBend
import OrientedSeamJacobian
import LinearizedNormalInverse

open Filter Set
open scoped NNReal Topology
noncomputable section
namespace DRSelection.OrientedSeam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two affine branches with a common value at `x₀`. Their derivatives
agree on displacements tangent to the shared hyperplane. -/
noncomputable def affinePieces (x₀ y₀ : E) (n : E →L[ℝ] ℝ) (A B : E ≃L[ℝ] E) (x : E) : E :=
  y₀ + if n (x-x₀) ≤ 0 then A (x-x₀) else B (x-x₀)

/-- Agreement on the interface and matching positive determinant signs give
a bi-Lipschitz homeomorphism of the whole space. The two branches may have
different slopes in the direction transverse to the interface. -/
theorem two_halfspaces_homeomorph (x₀ y₀ : E) (n : E →L[ℝ] ℝ) (A B : E ≃L[ℝ] E)
    (normal : ∃ h, n h=1) (agree : ∀ z, n z=0 → A z=B z)
    (posA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)
    (posB : 0 < LinearMap.det B.toLinearEquiv.toLinearMap) :
    ∃ H : E ≃ₜ E, (∀ x, H x = affinePieces x₀ y₀ n A B x) ∧
      (∃ k : ℝ≥0, LipschitzWith k H) ∧ (∃ k : ℝ≥0, LipschitzWith k H.symm) := by
  obtain ⟨w,scale,rep⟩ := Univalence.oriented_seam_rank_one A B n normal agree posA posB
  let M := bendHomeomorph n w scale
  let H := (((Homeomorph.addLeft (-x₀)).trans M).trans A.toHomeomorph).trans (Homeomorph.addLeft y₀)
  refine ⟨H,?_,?_,?_⟩
  · intro x
    change y₀ + A (bend n w (-x₀+x)) = _
    rw [show -x₀+x = x-x₀ by abel]
    by_cases neg : n (x-x₀) ≤ 0
    · simp only [affinePieces,if_pos neg,bend,max_eq_left neg,zero_smul,add_zero]
    · simp only [affinePieces, if_neg neg, bend, max_eq_right (le_of_not_ge neg), rep]
  · obtain ⟨k,lip⟩ := bend_lipschitz n w
    have lipFrom := (LipschitzWith.const (-x₀)).add (LipschitzWith.id (α := E))
    have lipTo := (LipschitzWith.const y₀).add (LipschitzWith.id (α := E))
    exact ⟨_,lipTo.comp (A.lipschitz.comp (lip.comp lipFrom))⟩
  · obtain ⟨k,lip⟩ := unbend_lipschitz n w
    have lipFrom := (LipschitzWith.const (-y₀)).add (LipschitzWith.id (α := E))
    have lipTo := (LipschitzWith.const (- -x₀)).add (LipschitzWith.id (α := E))
    exact ⟨_,lipTo.comp (lip.comp (A.symm.lipschitz.comp lipFrom))⟩

/-- At a single interface the linearized normal map may have a genuine kink.
The bi-Lipschitz charts for its two affine pieces still give a local chart
for the nonlinear normal map. -/
theorem two_halfspaces_normal_chart (f P : E → E) {k : ℝ≥0} (hP : LipschitzWith k P)
    (x₀ y₀ : E) (J : E →L[ℝ] E) (df : HasStrictFDerivAt f J (P x₀))
    (n : E →L[ℝ] ℝ) (A B : E ≃L[ℝ] E) (normal : ∃ h, n h=1)
    (agree : ∀ z, n z=0 → A z=B z) (posA : 0 < LinearMap.det A.toLinearEquiv.toLinearMap)
    (posB : 0 < LinearMap.det B.toLinearEquiv.toLinearMap) (c : E)
    (pieces : ∀ᶠ z in 𝓝 x₀, affinePieces x₀ y₀ n A B z = J (P z) + (z-P z) + c) :
    ∃ e : PartialHomeomorph E E, x₀ ∈ e.source ∧ (fun z => f (P z) + (z-P z)) = e := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨H,hH,_,k',lip⟩ := two_halfspaces_homeomorph x₀ y₀ n A B normal agree posA posB
  apply Univalence.normal_map_chart f P hP x₀ J df H lip c
  exact pieces.mono (fun z hz => (hH z).trans hz)

end DRSelection.OrientedSeam
