import OuterScoreMetric
import ScoreEquicontinuity

/-! # The conditional score modulus in outer data probability

The exceptional data set is dominated directly by a loss of uniform
accuracy of the selected empirical rank. The finite bracket law bounds
the outer probability of that event at every sample size. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets DRSelection.StochasticZ
variable {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]

/-- The outer probability over data of a conditional tail probability above
α tends to zero, at a deterministic radius h in the original coordinates.
Neither of these two exceptional sections need be measurable. -/
theorem controlled_score_outer_equicontinuity (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W) (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (iid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (L B M : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : (n : ℕ) → Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (Z : (n : ℕ) → (Fin n → ℝ) → V n → ℝ)
    (control : ∀ n, 0 < n → ProjectionControl (Q n) (Z n))
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ h > (0:ℝ), Tendsto (fun n => μ.real {ω |
      let f := observedScore X a b D Y n ω
      α < (Q n).real {v | ∃ t s, nearby h t s ∧ ε < |Z n (f t) v-Z n (f s) v|}}) atTop (𝓝 0) := by
  let R := scoreRadius L B
  have hR : 0 < R := by dsimp [R,scoreRadius]; positivity
  obtain ⟨K,hr,hp⟩ := (((oscillationRate_zero d R).eventually (gt_mem_nhds hε)).and
    (oscillationFailure_zero.eventually (gt_mem_nhds hα))).exists
  obtain ⟨h,hh,metric⟩ := metric_radius_of_rank P X d a b D Y hD hY L B M
    hL hB hM coeff bound stripBound (mul_pos hR (weight_pos K))
  refine ⟨h,hh,?_⟩
  let bad (n : ℕ) (ω : O) := α < (Q n).real {v | ∃ t s, nearby h t s ∧
    ε < |Z n (observedScore X a b D Y n ω t) v-Z n (observedScore X a b D Y n ω s) v|}
  have good : ∀ᶠ p in outerFilter atTop (fun _ => μ.toOuterMeasure), ¬bad p.1 p.2 := by
    filter_upwards [selected_rank_outer μ P X ind iid law D Y hD hY M hM stripBound hh,
      eventually_positive_size μ] with p ranks pos
    let n := p.1
    let ω := p.2
    have osc := projection_score_oscillation (Q n) pos (Z n) (control n pos) d
      (fun x i => a x (X i.val ω)) (fun x i => b x (X i.val ω)) (dataSet X D n ω)
      (dataOutcome X Y n ω) L B hL hB (fun x z hx hz e he near i => coeff x z hx hz e he near (X i.val ω))
      (fun x hx i hi => bound x hx (X i.val ω) hi) K
    apply not_lt_of_ge ((le_trans (measureReal_mono (μ:=Q n) ?_) osc).trans (le_of_lt hp))
    rintro v ⟨t,s,near,ex⟩
    exact ⟨t,s,metric n pos ω ranks t s near,lt_trans hr ex⟩
  simpa only [not_not,bad] using outer_bad_zero μ (fun n ω => ¬bad n ω) good

/-- The paper's centered Gaussian multiplier score satisfies the conditional
equicontinuity bound in outer data probability. -/
theorem gaussian_score_outer_equicontinuity (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W) (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (iid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (d : ℕ) (a b : (Fin d → ℝ) → W → ℝ) (D : Set W) (Y : W → ℝ)
    (hD : MeasurableSet D) (hY : Measurable Y) (L B M : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (bound : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : (n : ℕ) → Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : (n : ℕ) → Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hG : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ h > (0:ℝ), Tendsto (fun n => μ.real {ω |
      let f := observedScore X a b D Y n ω
      α < (Q n).real {v | ∃ t s, nearby h t s ∧
        ε < |projection (f t) (w n) v-projection (f s) (w n) v|}}) atTop (𝓝 0) :=
  controlled_score_outer_equicontinuity μ P X ind iid law d a b D Y hD hY L B M hL hB hM
    coeff bound stripBound Q (fun n v => projection v (w n))
    (fun n hn => gaussian_projectionControl (Q n) hn (w n) (hw n) (hi n) (hG n)) hε hα

end DRSelection.FCLT.Chaining
