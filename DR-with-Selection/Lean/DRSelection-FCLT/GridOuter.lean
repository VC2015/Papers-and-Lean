import OuterWeak
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite-dimensional approximation of possibly nonmeasurable empirical processes. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section
namespace DRSelection.OuterWeak

/-- If each fixed approximation level has a weak limit, the approximating limits
converge weakly, and empirical approximation error is negligible in the iterated
limit, the unrestricted statistic converges in the outer-expectation sense.
The argument does not choose a single measurable process obeying a functional CLT. -/
theorem hj_of_iterated_approximation
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ωn n)) (X : ℕ → ∀ n, Ωn n → E) (Y : ∀ n, Ωn n → E)
    (hX : ∀ k n, Measurable (X k n)) (ν : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (hfixed : ∀ k, Tendsto (fun n => (P n).map (hX k n).aemeasurable) atTop (𝓝 (ν k)))
    (hlim : Tendsto ν atTop (𝓝 μ))
    (happrox : ∀ δ t : ℝ, 0 < δ → 0 < t → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      (P n : Measure (Ωn n)).real {w | δ ≤ dist (X k n w) (Y n w)} < t)
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => upper (P n) (fun w => f (Y n w))) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) ∧
    Tendsto (fun n => lower (P n) (fun w => f (Y n w))) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  let bad := fun k n ε => {w | ε ≤ |f (Y n w) - f (X k n w)|}
  have htest (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
      ∀ᶠ k in atTop, ∀ᶠ n in atTop, (P n : Measure (Ωn n)).real (bad k n ε) < t := by
    obtain ⟨r,F,hrpos,hF,hzero,hosc⟩ := closed_oscillation_sets μ f.continuous ε hε
    obtain ⟨j,hj⟩ : ∃ j, (μ : Measure E) (F j) < ENNReal.ofReal (t/4) := by
      apply iInf_lt_iff.mp
      rw [hzero]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hk := eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hF j)).trans_lt hj)
    filter_upwards [hk, happrox (r j) (t/2) (hrpos j) (by linarith)] with k hk hk'
    have hquarter : ENNReal.ofReal (t/4) < ENNReal.ofReal (t/2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hn := eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hfixed k) (hF j)).trans_lt
        (hk.trans hquarter))
    filter_upwards [hn, hk'] with n hn hn'
    rw [ProbabilityMeasure.map_apply' _ _ (hF j).measurableSet] at hn
    have hsub : bad k n ε ⊆ (X k n) ⁻¹' F j ∪ {w | r j ≤ dist (X k n w) (Y n w)} := by
      intro w hw
      by_cases hd : r j ≤ dist (X k n w) (Y n w)
      · exact Or.inr hd
      · exact Or.inl (hosc j (X k n w) (Y n w) (le_of_not_ge hd) hw)
    have hbad := (measureReal_mono (μ := (P n : Measure (Ωn n))) hsub).trans (measureReal_union_le _ _)
    have hFsmall : (P n : Measure (Ωn n)).real ((X k n) ⁻¹' F j) < t/2 :=
      ENNReal.toReal_lt_of_lt_ofReal hn
    linarith
  let I := fun k n => ∫ w, f (X k n w) ∂(P n : Measure (Ωn n))
  let J := fun k => ∫ x, f x ∂(ν k : Measure E)
  have hI k : Tendsto (I k) atTop (𝓝 (J k)) := by
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hfixed k) f
    refine h.congr' (Eventually.of_forall (fun n => ?_))
    exact integral_map (hX k n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hJ : Tendsto J atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have bounds k n ε (hε : 0 ≤ ε) :=
    discrepancy_bounds (P n) (fun w => f (Y n w)) (fun w => f (X k n w))
      (f.continuous.measurable.comp (hX k n))
      ((f.integrable ((P n).map (hX k n).aemeasurable : Measure E)).comp_aemeasurable
        (hX k n).aemeasurable)
      (2 * ‖f‖) (fun w => f.dist_le_two_norm (Y n w) (X k n w)) ε hε
  have transfer (u : ℕ → ℝ)
      (hb : ∀ k n ε, 0 ≤ ε → |u n - I k n| ≤ ε +
        (P n : Measure (Ωn n)).real (bad k n ε) * (2 * ‖f‖)) :
      Tendsto u atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have hp : 0 < η / 4 := by linarith
    have hd : 0 < 2 * ‖f‖ + 1 := by positivity
    let t := (η/4) / (2 * ‖f‖ + 1)
    have ht : 0 < t := div_pos hp hd
    obtain ⟨k, hk, hj⟩ := ((htest (η/4) t hp ht).and (Metric.tendsto_nhds.mp hJ (η/4) hp)).exists
    filter_upwards [hk, Metric.tendsto_nhds.mp (hI k) (η/4) hp] with n hn hi
    have hmul := mul_lt_mul_of_pos_right hn hd
    have hcalc : t * (2 * ‖f‖ + 1) = η/4 := div_mul_cancel₀ _ (ne_of_gt hd)
    rw [hcalc, mul_add, mul_one] at hmul
    have hpositive := measureReal_nonneg (μ := (P n : Measure (Ωn n))) (s := bad k n (η/4))
    have h₁ := dist_triangle (u n) (I k n) (J k)
    have h₂ := dist_triangle (u n) (J k) (∫ x, f x ∂(μ : Measure E))
    rw [Real.dist_eq (u n) (I k n)] at h₁
    linarith [hb k n (η/4) hp.le]
  exact ⟨transfer _ (fun k n ε hε => (bounds k n ε hε).1),
    transfer _ (fun k n ε hε => (bounds k n ε hε).2)⟩

/-- At level k a finite vector of evaluations of Yₙ is measurable and has a
finite-dimensional weak limit. Continuous reconstruction returns that vector to E.
The empirical approximation is in iterated outer probability, whereas reconstruction
of a path from the target law is assumed to converge almost surely. These hypotheses
yield the unconditional Hoffmann–Jørgensen conclusion for every bounded continuous
test, including when Yₙ is not measurable as an E-valued function. -/
theorem hj_from_finite_grids
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ωn n)) (Y : ∀ n, Ωn n → E) (μ : ProbabilityMeasure E)
    (d : ℕ → ℕ) (p : ∀ k, E → (Fin (d k) → ℝ))
    (R : ∀ k, (Fin (d k) → ℝ) → E)
    (hp : ∀ k, Measurable (p k)) (hR : ∀ k, Continuous (R k))
    (hY : ∀ k n, Measurable (p k ∘ Y n))
    (hfinite : ∀ k, Tendsto (fun n => (P n).map (hY k n).aemeasurable) atTop
      (𝓝 (μ.map (hp k).aemeasurable)))
    (htarget : ∀ᵐ x ∂(μ : Measure E), Tendsto (fun k => R k (p k x)) atTop (𝓝 x))
    (happrox : ∀ δ t : ℝ, 0 < δ → 0 < t → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      (P n : Measure (Ωn n)).real {w | δ ≤ dist (R k (p k (Y n w))) (Y n w)} < t)
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => upper (P n) (fun w => f (Y n w))) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) ∧
    Tendsto (fun n => lower (P n) (fun w => f (Y n w))) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  let X := fun k n => R k ∘ (p k ∘ Y n)
  have hX (k n : ℕ) : Measurable (X k n) := (hR k).measurable.comp (hY k n)
  have hRp (k : ℕ) : Measurable (R k ∘ p k) := (hR k).measurable.comp (hp k)
  let ν := fun k => μ.map (hRp k).aemeasurable
  apply hj_of_iterated_approximation P X Y hX ν μ _ _ happrox f
  · intro k
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hfinite k) (hR k)
    have hlim : (μ.map (hp k).aemeasurable).map (hR k).measurable.aemeasurable = ν k := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map (hR k).measurable (hp k)
    rw [hlim] at hm
    refine hm.congr' (Eventually.of_forall (fun n => ?_))
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (hR k).measurable (hY k n)
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have h := tendsto_integral_of_dominated_convergence (μ := (μ : Measure E))
      (F := fun k x => g (R k (p k x))) (f := fun x => g x) (fun _ => ‖g‖)
      (fun k => (g.continuous.measurable.comp (hRp k)).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall (fun x => g.norm_coe_le_norm _))
      (htarget.mono (fun x hx => g.continuous.continuousAt.tendsto.comp hx))
    apply h.congr' (Eventually.of_forall (fun k => ?_))
    exact (integral_map (hRp k).aemeasurable g.continuous.measurable.aestronglyMeasurable).symm

end DRSelection.OuterWeak
