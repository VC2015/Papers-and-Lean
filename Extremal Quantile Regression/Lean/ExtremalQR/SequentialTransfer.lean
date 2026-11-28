import ExtremalQR.FeasibleJoint
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace ExtremalQR.Spacings
noncomputable section

/-- A sequential approximation on bounded sets transfers to the original
sample space. The vector z is tight and u converges in probability. No
representation of either the original variables or their limits is needed. -/
theorem sequential_remainder {Ω E A : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace A] (P : Measure Ω) (z : ℕ → Ω → E) (u : ℕ → Ω → A)
    (c : A) (R : ℕ → Ω → ℝ)
    (tight : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P {w | M ≤ ‖z n w‖} ≤ η)
    (cv : Converges P u c)
    (seq : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (w : ℕ → Ω) (v : E),
      Tendsto (fun i => z (j i) (w i)) atTop (𝓝 v) →
      Tendsto (fun i => u (j i) (w i)) atTop (𝓝 c) → Tendsto (fun i => R (j i) (w i)) atTop (𝓝 0)) :
    Converges P R 0 := by
  intro ε he
  have compact (M : ℝ) : ∃ k : ℕ, ∀ n ≥ k, ∀ w, ‖z n w‖ ≤ M →
      dist (u n w) c < 1/((k:ℝ)+1) → dist (R n w) 0 < ε := by
    by_contra bad
    push_neg at bad
    choose n hn w hz hu hr using bad
    have nt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
    have sm : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
    have ut : Tendsto (fun k => u (n k) (w k)) atTop (𝓝 c) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hu k).le) sm
    have inside k : z (n k) (w k) ∈ Metric.closedBall (0:E) M := by simpa using hz k
    obtain ⟨v,_,i,ii,zlim⟩ := (isCompact_closedBall (0:E) M).tendsto_subseq inside
    have rl := seq (n ∘ i) (nt.comp ii.tendsto_atTop) (w ∘ i) v zlim (ut.comp ii.tendsto_atTop)
    obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp rl ε he).exists
    exact (not_lt_of_ge (hr (i k))) hk
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  have ηp : 0 < η/2 := ENNReal.div_pos_iff.mpr ⟨hη.ne',by norm_num⟩
  obtain ⟨M,_,ht⟩ := tight (η/2) ηp
  obtain ⟨k,hk⟩ := compact M
  have hp := (cv (1/((k:ℝ)+1)) (by positivity)).eventually_le_const ηp
  apply eventually_atTop.mp
  filter_upwards [ht,hp,eventually_ge_atTop k] with n tn pn kn
  apply (measure_mono _).trans ((measure_union_le (μ := P) {w | M ≤ ‖z n w‖} {w | 1/((k:ℝ)+1) ≤ dist (u n w) c}).trans (by simpa using add_le_add tn pn))
  intro w hw
  by_contra h
  exact (not_lt_of_ge hw) (hk n kn w (le_of_not_ge fun h' => h (Or.inl h')) (lt_of_not_ge fun h' => h (Or.inr h')))
end
end ExtremalQR.Spacings
