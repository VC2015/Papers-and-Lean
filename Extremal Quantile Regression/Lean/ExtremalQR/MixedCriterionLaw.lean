import ExtremalQR.RegressionArgminLaw

/-! Fréchet tests may contain strictly interior and strictly exterior
coefficients at the same time. Exterior coordinates diverge in probability.
Their dependence on the interior coordinates is unrestricted. -/
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal Topology
namespace ExtremalQR.Extreme
noncomputable section

theorem mixed_criterion_law {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : ProbabilityMeasure Ω)
    (I : Finset (Fin m)) (A X : ℕ → Ω → Fin m → ℝ)
    (mA : ∀ n, Measurable (A n))
    (ν : ProbabilityMeasure (Fin m → ℝ))
    (interior : Tendsto (fun n => P.map (mA n).aemeasurable) atTop (𝓝 ν))
    (agree : ∀ n w i, i ∈ I → X n w i = A n w i)
    (exterior : ∀ i ∉ I, ∀ b : ℝ, Tendsto (fun n => (P : Measure Ω) {w | X n w i ≤ b}) atTop (𝓝 0)) :
    let insertTop := fun (v : Fin m → ℝ) i => if i ∈ I then (v i : EReal) else ⊤
    let allValues := fun n w (i : Fin m) => (X n w i : EReal)
    ∀ (h : Measurable insertTop) (hX : ∀ n, Measurable (allValues n)),
      Tendsto (fun n => P.map (hX n).aemeasurable) atTop (𝓝 (ν.map h.aemeasurable)) := by
  intro insertTop allValues h hX
  letI := metrizableSpaceMetric EReal
  have ct : Continuous insertTop := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ I
    · simpa only [insertTop,if_pos hi] using continuous_coe_real_ereal.comp (continuous_apply i (π := fun _ : Fin m => ℝ))
    · simpa only [insertTop,if_neg hi] using (continuous_const : Continuous (fun _ : Fin m → ℝ => (⊤:EReal)))
  let proxy := fun n => insertTop ∘ A n
  have weak : Tendsto (fun n => P.map (h.comp (mA n)).aemeasurable) atTop (𝓝 (ν.map h.aemeasurable)) := by
    convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ interior ct using 1
    funext n
    apply Subtype.ext
    exact (Measure.map_map h (mA n)).symm
  apply StochasticArgmin.weak_of_close P allValues proxy hX (fun n => h.comp (mA n)) _ weak
  intro ε he
  obtain ⟨b,_,hb⟩ := EReal.nhds_top_basis.mem_iff.mp (ball_mem_nhds (⊤ : EReal) he)
  let J := Finset.univ \ I
  let bad := fun n (i : Fin m) => {w | X n w i ≤ b}
  have mass (n) : (P : Measure Ω) {w | ε ≤ dist (allValues n w) (proxy n w)} ≤
      ∑ i ∈ J, (P : Measure Ω) (bad n i) := by
    apply le_trans (measure_mono (t := ⋃ i ∈ J, bad n i) ?_) (measure_biUnion_finset_le _ _)
    intro w hw
    change ε ≤ dist (allValues n w) (proxy n w) at hw
    by_contra absent
    apply (not_lt_of_ge hw)
    apply (dist_pi_lt_iff he).mpr
    intro i
    change dist (X n w i : EReal) (if i ∈ I then (A n w i : EReal) else ⊤) < ε
    by_cases hi : i ∈ I
    · simpa [hi,agree n w i hi] using he
    · rw [if_neg hi]
      apply hb
      exact EReal.coe_lt_coe_iff.mpr (lt_of_not_ge (fun hlow => absent
        (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,hlow⟩)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (.of_forall fun _ => zero_le _) (.of_forall mass)
  simpa using tendsto_finset_sum J (fun i hi => exterior i (Finset.mem_sdiff.mp hi).2 b)

end
end ExtremalQR.Extreme
