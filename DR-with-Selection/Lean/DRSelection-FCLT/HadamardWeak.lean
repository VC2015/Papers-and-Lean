import HadamardDelta
import WeakInference
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Unconditional stochastic delta method for measurable random elements of
possibly nonseparable normed spaces. Tightness is required in the tangent set
of the limit law. The finite-sample directions may lie outside that set. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace DRSelection.HadamardDelta

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]

/-- A Borel limit law puts arbitrarily high probability on compact subsets
of the tangent set. No measurability of the tangent set itself is required. -/
noncomputable def TightIn (μ : ProbabilityMeasure E) (T : Set E) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ K : Set E, IsCompact K ∧ K ⊆ T ∧ (μ : Measure E) Kᶜ < η

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (P : ∀ n, ProbabilityMeasure (Ω n)) (V : ∀ n, Ω n → E)
  (hV : ∀ n, AEMeasurable (V n) (P n)) {μ : ProbabilityMeasure E}
  {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F} {t : ℕ → ℝ}

/-- Weak convergence of the rescaled input to a tight tangent-supported law
implies that the nonlinear remainder converges to zero in outer probability.
The original statistic need only lie in its domain with probability tending to one. -/
theorem remainder_in_probability (hF : HasTangentialDeriv f D T x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hweak : Tendsto (fun n => (P n).map (hV n)) atTop (𝓝 μ))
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
  have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hB
  have hm : (μ : Measure E) B ≤ (μ : Measure E) Kᶜ :=
    measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hδ K))
  have he := eventually_lt_of_limsup_lt (hbound.trans_lt (hm.trans_lt hKmass))
  filter_upwards [he,ENNReal.tendsto_nhds_zero.mp hD _ hhalf,hp,ht.eventually_lt_const hδ]
    with n hn hd hpos hsmall
  rw [ProbabilityMeasure.map_apply' (P n) (hV n) hB.measurableSet] at hn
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

/-- The two input laws below are unconditional: the base direction and the
sum of the base and bootstrap directions can have different tangent-supported
weak limits. The moving-base error then vanishes in outer probability on
the joint experiment. -/
theorem bootstrap_remainder_in_probability
    (B : ∀ n, Ω n → E) (hS : ∀ n, AEMeasurable (fun w => V n w+B n w) (P n))
    {ν : ProbabilityMeasure E} (hF : HasTangentialDeriv f D T x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hweak : Tendsto (fun n => (P n).map (hV n)) atTop (𝓝 μ))
    (hsum : Tendsto (fun n => (P n).map (hS n)) atTop (𝓝 ν))
    (hμ : TightIn μ T) (hν : TightIn ν T)
    (hD : Tendsto (fun n => (P n : Measure (Ω n)) {w | x+t n • V n w ∉ D}) atTop (𝓝 0))
    (hDb : Tendsto (fun n => (P n : Measure (Ω n))
        {w | (x+t n • V n w) + t n • B n w ∉ D}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n : Measure (Ω n))
      {w | ε ≤ ‖change f (x+t n • V n w) (t n) (B n w) - L (B n w)‖}) atTop (𝓝 0) := by
  intro ε hε
  let R := fun (n : ℕ) (v : E) => change f x (t n) v - L v
  have ha := remainder_in_probability P V hV hF ht hp hweak hμ hD (ε/2) (half_pos hε)
  have hs := remainder_in_probability P (fun n w => V n w+B n w) hS hF ht hp hsum hν
    (by simpa [smul_add,add_assoc] using hDb) (ε/2) (half_pos hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (P n : Measure (Ω n)) {w | ε/2 ≤ ‖R n (V n w + B n w)‖} +
      (P n : Measure (Ω n)) {w | ε/2 ≤ ‖R n (V n w)‖}) atTop (𝓝 0) from by
        simpa only [add_zero] using hs.add ha) (fun _ => zero_le _)
  intro n
  apply (measure_mono _).trans (measure_union_le _ _)
  intro w hw
  by_contra h
  simp only [mem_union,mem_setOf_eq,not_or,not_le] at h
  rw [mem_setOf_eq,moving_remainder_eq] at hw
  exact (not_lt_of_ge hw) ((norm_sub_le _ _).trans_lt (by
    simpa only [add_halves] using add_lt_add h.1 h.2))

variable [MeasurableSpace F] [BorelSpace F]

/-- The plug-in functional has weak limit equal to the image of the input
limit law under its derivative. This statement concerns ordinary laws of
measurable processes with their Borel norm topology. -/
theorem weak_delta_method (hF : HasTangentialDeriv f D T x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hweak : Tendsto (fun n => (P n).map (hV n)) atTop (𝓝 μ))
    (htight : TightIn μ T)
    (hD : Tendsto (fun n => (P n : Measure (Ω n)) {w | x+t n • V n w ∉ D}) atTop (𝓝 0))
    (hY : ∀ n, AEMeasurable (fun w => change f x (t n) (V n w)) (P n)) :
    Tendsto (fun n => (P n).map (hY n)) atTop (𝓝 (μ.map L.continuous.measurable.aemeasurable)) := by
  apply DRSelection.Inference.weak_limit_of_representation P V _ hV hY L L.continuous μ hweak
  intro ε hε
  simpa only [dist_eq_norm_sub',Function.comp_def] using
    remainder_in_probability P V hV hF ht hp hweak htight hD ε hε

end DRSelection.HadamardDelta
