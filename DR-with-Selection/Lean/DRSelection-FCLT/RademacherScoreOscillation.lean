import ScoreGaussianOscillation
import SignEdges

open Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
universe u
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets DRSelection.Inference
variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem rawProjection_eq {N : ℕ} (f : Fin N → ℝ) (w : Fin N → Ω → ℝ) (ω : Ω) :
    rawProjection f w ω = (∑ i, f i * w i ω) / Real.sqrt N := by
  simp only [rawProjection, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Independent signs give the same empirical-rank modulus for uncentered
scores as the centered Gaussian construction. -/
theorem rademacher_score_oscillation (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (hN : 0 < N) (w : Fin N → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hS : ∀ i, Q.map (w i) = signLaw)
    (d : ℕ) (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B) (K : ℕ) :
    let f := scoreVector a b D Y
    let R := scoreRadius L B
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ (R*weight K)^2 ∧
      oscillationRate d R K < |rawProjection (f t) w ω-rawProjection (f s) w ω|} ≤ oscillationFailure K :=
  projection_score_oscillation Q hN _ (rademacher_projectionControl Q w hw hi hS) d a b D Y L B hL hB coeff bound K

/-- A single empirical distance works at every sample size and for every data
array, including ties in the outcome. Both the array and the sign space may
vary with sample size. -/
theorem uniform_rademacher_score_modulus
    (d : ℕ) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ δ > (0 : ℝ),
    ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {N : ℕ} (_ : 0 < N) (w : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (w i))
    (_ : iIndepFun w Q) (_ : ∀ i, Q.map (w i) = signLaw)
    (a b : (Fin d → ℝ) → Fin N → ℝ) (D : Set (Fin N)) (Y : Fin N → ℝ)
    (_ : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (_ : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B),
    let f := scoreVector a b D Y
    Q.real {ω | ∃ t s, sampleSq (f t-f s) ≤ δ^2 ∧
      ε < |rawProjection (f t) w ω-rawProjection (f s) w ω|} < α := by
  obtain ⟨δ,hδ,modulus⟩ := uniform_projection_score_modulus.{u} d L B hL hB hε hα
  refine ⟨δ,hδ,?_⟩
  intro Ω mΩ Q hpQ N hN w hw hi hS
  exact modulus Q hN _ (rademacher_projectionControl Q w hw hi hS)

end DRSelection.FCLT.Chaining
