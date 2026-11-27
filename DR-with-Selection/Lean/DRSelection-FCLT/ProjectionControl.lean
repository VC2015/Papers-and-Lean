import EmpiricalProjection

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace DRSelection.FCLT.Chaining

/-- Chaining requires continuity of the realized projection in the empirical
quadratic metric, together with a probability bound on every finite edge. -/
structure ProjectionControl {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Q : Measure Ω) (Z : (Fin N → ℝ) → Ω → ℝ) : Prop where
  pathwise : ∀ ω, ∃ C : ℝ, ∀ f g s, 0 ≤ s → sampleSq (f-g) ≤ s^2 → |Z f ω-Z g ω| ≤ C*s
  tail : ∀ f g σ u, 0 < σ → sampleSq (f-g) ≤ σ^2 →
    Q.real {ω | σ*u < |Z f ω-Z g ω|} ≤ 2*Real.exp (1/2-u)

/-- For centered Gaussian multipliers the loaded variance is bounded by
the uncentered empirical squared distance. -/
theorem gaussian_projectionControl {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) (w : Fin N → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hG : ∀ i, Q.map (w i) = gaussianReal 0 1) :
    ProjectionControl Q (fun f => projection f w) := by
  constructor
  · intro ω
    refine ⟨Real.sqrt (∑ i, w i ω^2),fun f g s hs h => ?_⟩
    rw [←projection_sub]
    exact projection_abs_le hN _ w ω hs h
  · intro f g σ u hσ h
    simp_rw [←projection_sub]
    exact DRSelection.Inference.gaussian_edge_tail Q w hw hi hG (loading (f-g)) σ u hσ
      ((centered_energy hN _).trans h)

end DRSelection.FCLT.Chaining
