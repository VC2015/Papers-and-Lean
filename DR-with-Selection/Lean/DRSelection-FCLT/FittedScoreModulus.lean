import OuterScoreEquicontinuity

/-! Conditional negligibility when the nuisance index is estimated.
The fitted indices and the supremum event need not be measurable. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining

/-- Uniform consistency of fitted indices transfers the full-class
conditional modulus to their multiplier-process differences, measured
in outer data probability. At a common threshold, the closeness condition
reduces to the coordinatewise nuisance-parameter error. -/
theorem fitted_score_modulus {O A : Type*} [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : (n : ℕ) → Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] {d : ℕ}
    (process : (n : ℕ) → O → ScoreIndex d → V n → ℝ)
    (fit oracle : ℕ → O → A → ScoreIndex d)
    (consistent : ∀ h > (0:ℝ), Tendsto (fun n => μ.real {ω | ∃ a, ¬nearby h (fit n ω a) (oracle n ω a)})
      atTop (𝓝 0))
    (equi : ∀ ε > (0:ℝ), ∀ α > (0:ℝ), ∃ h > (0:ℝ), Tendsto (fun n => μ.real {ω |
      α < (Q n).real {v | ∃ t s, nearby h t s ∧ ε < |process n ω t v-process n ω s v|}}) atTop (𝓝 0))
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    Tendsto (fun n => μ.real {ω |
      α < (Q n).real {v | ∃ a, ε < |process n ω (fit n ω a) v-process n ω (oracle n ω a) v|}})
      atTop (𝓝 0) := by
  obtain ⟨h,hh,modulus⟩ := equi ε hε α hα
  let badfit (n : ℕ) := {ω | ∃ a, ¬nearby h (fit n ω a) (oracle n ω a)}
  let badosc (n : ℕ) := {ω | α < (Q n).real {v | ∃ t s, nearby h t s ∧
    ε < |process n ω t v-process n ω s v|}}
  have total : Tendsto (fun n => μ.real (badfit n) + μ.real (badosc n)) atTop (𝓝 0) := by
    simpa only [badfit,badosc,add_zero] using (consistent h hh).add modulus
  apply squeeze_zero (fun _ => measureReal_nonneg) _ total
  intro n
  apply (measureReal_mono (μ:=μ) (s₂:=badfit n ∪ badosc n) ?_).trans (measureReal_union_le _ _)
  intro ω ex
  by_cases fail : ω ∈ badfit n
  · exact Or.inl fail
  · right
    apply lt_of_lt_of_le ex (measureReal_mono (μ:=Q n) ?_)
    rintro v ⟨a,near⟩
    exact ⟨fit n ω a,oracle n ω a,not_not.mp (fun he => fail ⟨a,he⟩),near⟩

end DRSelection.FCLT.Chaining
