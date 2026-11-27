import HJConvergingTogether
import HadamardWeak

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (P : ∀ n, ProbabilityMeasure (Ω n)) (V : ∀ n, Ω n → E) {μ : ProbabilityMeasure E}
  {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F} {t : ℕ → ℝ}

/-- The Hadamard linearization error vanishes in outer probability when the
input converges in Hoffmann–Jørgensen's sense to a law tight on the tangent
set. Both the input and the nonlinear change may be nonmeasurable. -/
theorem hj_remainder_in_outer_probability (hF : HasTangentialDeriv f D T x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun w => g (V n w))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E))))
    (htight : TightIn μ T)
    (hD : Tendsto (fun n => (P n : Measure (Ω n)) {w | x+t n • V n w ∉ D}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n : Measure (Ω n))
      {w | ε ≤ ‖change f x (t n) (V n w) - L (V n w)‖}) atTop (𝓝 0) := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  have hhalf : 0 < η/2 := ENNReal.half_pos hη.ne'
  obtain ⟨K,hK,hKT,hKmass⟩ := htight _ hhalf
  obtain ⟨δ,hδ,hs⟩ := uniform_near_compact hF hK hKT hε
  let B := (Metric.thickening δ K)ᶜ
  have hB : IsClosed B := Metric.isOpen_thickening.isClosed_compl
  have hbound := OuterWeak.hj_limsup_closed P V μ hweak hB
  have hm : (μ : Measure E) B ≤ (μ : Measure E) Kᶜ :=
    measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hδ K))
  have he := eventually_lt_of_limsup_lt (hbound.trans_lt (hm.trans_lt hKmass))
  filter_upwards [he,ENNReal.tendsto_nhds_zero.mp hD _ hhalf,hp,ht.eventually_lt_const hδ]
    with n hn hd hpos hsmall
  have incl : {w | ε ≤ ‖change f x (t n) (V n w) - L (V n w)‖} ⊆
      (V n) ⁻¹' B ∪ {w | x+t n • V n w ∉ D} := by
    intro w hw
    by_contra! h
    simp only [mem_union,not_or] at h
    have hmem : V n w ∈ Metric.thickening δ K := by simpa [B] using h.1
    have hvalid : x+t n • V n w ∈ D := by simpa using h.2
    obtain ⟨k,hk,hnear⟩ := Metric.mem_thickening_iff.mp hmem
    exact (not_lt_of_ge hw) (hs _ _ hpos hsmall hvalid ⟨k,hk,(dist_comm k (V n w)) ▸ hnear⟩)
  exact (measure_mono incl).trans ((measure_union_le _ _).trans
    ((add_le_add hn.le hd).trans_eq (ENNReal.add_halves η)))

variable [MeasurableSpace F] [BorelSpace F]

/-- For every bounded continuous test, the upper and lower expectations
of the nonlinear change converge to its expectation under the derivative
image of the input limit law. -/
theorem hj_delta_method (hF : HasTangentialDeriv f D T x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun w => g (V n w))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E))))
    (htight : TightIn μ T)
    (hD : Tendsto (fun n => (P n : Measure (Ω n)) {w | x+t n • V n w ∉ D}) atTop (𝓝 0))
    (g : F →ᵇ ℝ) :
    let ν := μ.map L.continuous.measurable.aemeasurable
    Tendsto (fun n => OuterWeak.upper (P n) (fun w => g (change f x (t n) (V n w)))) atTop
      (𝓝 (∫ y, g y ∂(ν : Measure F))) ∧
    Tendsto (fun n => OuterWeak.lower (P n) (fun w => g (change f x (t n) (V n w)))) atTop
      (𝓝 (∫ y, g y ∂(ν : Measure F))) := by
  apply OuterWeak.hj_converging_together P (fun n w => L (V n w)) (fun n w => change f x (t n) (V n w))
    (μ.map L.continuous.measurable.aemeasurable) _ _ g
  · intro φ
    have hm := integral_map (μ := (μ : Measure E)) L.continuous.measurable.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable
    rw [ProbabilityMeasure.toMeasure_map,hm]
    exact hweak (φ.compContinuous ⟨L,L.continuous⟩)
  · intro ε hε
    simpa only [dist_eq_norm_sub'] using hj_remainder_in_outer_probability P V hF ht hp hweak htight hD ε hε

end DRSelection.HadamardDelta
