import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! Weak convergence under a negligible perturbation of a measurable random process. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DRSelection.Inference

/-- If the distance between two coupled random elements converges to zero in probability,
weak convergence of the first law transfers to the second. The probability space can
depend on the sample size. The common state space can be any Borel metric space. -/
theorem weak_convergence_of_negligible_distance
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (X Y : ∀ n, Ω n → E)
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hY : ∀ n, AEMeasurable (Y n) (P n))
    (μ : ProbabilityMeasure E)
    (hweak : Tendsto (fun n => (P n).map (hX n)) atTop (𝓝 μ))
    (hclose : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (P n : Measure (Ω n)) {w | ε ≤ dist (X n w) (Y n w)}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (hY n)) atTop (𝓝 μ) := by
  let lawX := fun n => (P n).map (hX n)
  let lawY := fun n => (P n).map (hY n)
  have hclosed (F : Set E) (hF : IsClosed F) :
      atTop.limsup (fun n => (lawY n : Measure E) F) ≤ (μ : Measure E) F := by
    have hthick := tendsto_measure_cthickening_of_isClosed (μ := (μ : Measure E))
      (s := F) ⟨1, zero_lt_one, measure_ne_top _ _⟩ hF
    apply ge_of_tendsto (hthick.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    apply ENNReal.le_of_forall_pos_le_add
    intro t ht _
    have he := (hclose δ hδ).eventually_le_const (ENNReal.coe_pos.mpr ht)
    have hnear : (fun n => (lawY n : Measure E) F) ≤ᶠ[atTop]
        (fun n => (lawX n : Measure E) (Metric.cthickening δ F) + t) := by
      filter_upwards [he] with n hn
      rw [ProbabilityMeasure.map_apply' (P n) (hY n) hF.measurableSet,
        ProbabilityMeasure.map_apply' (P n) (hX n) Metric.isClosed_cthickening.measurableSet]
      have hsub : (Y n) ⁻¹' F ⊆ (X n) ⁻¹' Metric.cthickening δ F ∪
          {w | δ ≤ dist (X n w) (Y n w)} := by
        intro w hw
        by_cases hdist : δ ≤ dist (X n w) (Y n w)
        · exact Or.inr hdist
        · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hw (le_of_not_ge hdist))
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left hn _))
    refine (limsup_le_limsup hnear).trans ?_
    rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact add_le_add_right
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak Metric.isClosed_cthickening) _
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  apply BoundedContinuousFunction.tendsto_integral_of_forall_integral_le_liminf_integral
  intro f hf
  apply integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure hf
  intro G hG
  exact le_measure_liminf_of_limsup_measure_compl_le hG.measurableSet (hclosed Gᶜ hG.isClosed_compl)

/-- Continuous mapping and the negligible-distance result together transfer an
asymptotic representation to the estimator's law. -/
theorem weak_limit_of_representation
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (S : ∀ n, Ω n → E) (Y : ∀ n, Ω n → F)
    (hS : ∀ n, AEMeasurable (S n) (P n)) (hY : ∀ n, AEMeasurable (Y n) (P n))
    (T : E → F) (hT : Continuous T) (μ : ProbabilityMeasure E)
    (hweak : Tendsto (fun n => (P n).map (hS n)) atTop (𝓝 μ))
    (hclose : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (P n : Measure (Ω n)) {w | ε ≤ dist (T (S n w)) (Y n w)}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (hY n)) atTop (𝓝 (μ.map hT.measurable.aemeasurable)) := by
  have hTS (n) : AEMeasurable (T ∘ S n) (P n) := hT.measurable.comp_aemeasurable (hS n)
  apply weak_convergence_of_negligible_distance P (fun n => T ∘ S n) Y hTS hY _ _ hclose
  have hmapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak hT
  refine hmapped.congr' (Eventually.of_forall (fun n => ?_))
  apply ProbabilityMeasure.toMeasure_injective
  exact AEMeasurable.map_map_of_aemeasurable hT.measurable.aemeasurable (hS n)

/-- The two-step influence transformation is continuous in the norm topology, including
when its arguments are entire bounded measurable random processes in a sup-norm space. -/
theorem continuous_two_step_influence {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (K₁ : A →L[ℝ] A) (C : A →L[ℝ] B) (K₂ : B →L[ℝ] B) :
    Continuous (fun s : A × B => -(K₂ (s.2 - C (K₁ s.1)))) :=
  (K₂.continuous.comp (continuous_snd.sub (C.continuous.comp
    (K₁.continuous.comp continuous_fst)))).neg

end DRSelection.Inference
