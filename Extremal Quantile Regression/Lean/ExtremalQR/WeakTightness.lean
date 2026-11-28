import ExtremalQR.StochasticArgmin

/-! A weak limit gives the tightness bound needed for a moving quadratic
minimizer. The closed norm tails decrease to the empty set, so Portmanteau
controls their probabilities under the sample laws. -/
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace ExtremalQR.StochasticArgmin

theorem tight_of_weak {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (P : ProbabilityMeasure Ω) (z : ℕ → Ω → E)
    (mz : ∀ n, Measurable (z n)) (ν : ProbabilityMeasure E)
    (hz : Tendsto (fun n => P.map (mz n).aemeasurable) atTop (𝓝 ν)) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P.toMeasure {w | M ≤ ‖z n w‖} ≤ η := by
  let A := fun r : ℕ => {x : E | (r:ℝ) ≤ ‖x‖}
  have hA (r) : IsClosed (A r) := isClosed_le continuous_const continuous_norm
  have hlim := tendsto_measure_iInter_atTop (μ := ν.toMeasure) (fun r => (hA r).nullMeasurableSet)
    (show Antitone A by
      intro i j hij x hx
      exact (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast hij).trans (show (j:ℝ) ≤ ‖x‖ from hx))
    ⟨0,measure_ne_top _ _⟩
  have empty : ⋂ r, A r = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨r,hr⟩ := exists_nat_gt ‖x‖
    exact (not_le_of_gt hr) (mem_iInter.mp hx r)
  rw [empty,measure_empty] at hlim
  intro η hη
  obtain ⟨r,hr,hr'⟩ := ((hlim.eventually_lt_const hη).and (eventually_gt_atTop 0)).exists
  refine ⟨r,Nat.cast_pos.mpr hr',?_⟩
  have h := eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hz (hA r)).trans_lt hr)
  filter_upwards [h] with n hn
  rw [ProbabilityMeasure.map_apply' _ _ (hA r).measurableSet] at hn
  exact hn.le

end ExtremalQR.StochasticArgmin
