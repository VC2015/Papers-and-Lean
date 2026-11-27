import ScoreMetric

/-! # Conditional score equicontinuity in the original indices

The index radius is deterministic; on almost every data path the conditional
probability bound holds for every sufficiently large sample. In particular,
the perturbed parameter and threshold can be selected using that sample. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

variable {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]

/-- Convert an empirical-metric Gaussian or sub-Gaussian oscillation bound
to equicontinuity in the ordinary threshold and parameter coordinates. -/
theorem score_metric_transfer (μ : Measure O) (P : Measure W) [IsProbabilityMeasure P]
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
    (osc : ∀ n, 0 < n → ∀ ω K,
      let f := observedScore X a b D Y n ω
      let R := scoreRadius L B
      (Q n).real {v | ∃ t s, sampleSq (f t-f s) ≤ (R*weight K)^2 ∧
        oscillationRate d R K < |Z n (f t) v-Z n (f s) v|} ≤ oscillationFailure K)
    {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) :
    ∃ h > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      let f := observedScore X a b D Y n ω
      (Q n).real {v | ∃ t s, nearby h t s ∧ ε < |Z n (f t) v-Z n (f s) v|} < α := by
  let R := scoreRadius L B
  have hR : 0 < R := by dsimp [R,scoreRadius]; positivity
  obtain ⟨K,hr,hp⟩ := (((oscillationRate_zero d R).eventually (gt_mem_nhds hε)).and
    (oscillationFailure_zero.eventually (gt_mem_nhds hα))).exists
  obtain ⟨h,hh,metric⟩ := sampled_score_metric μ P X ind iid law d a b D Y hD hY L B M
    hL hB hM coeff bound stripBound (mul_pos hR (weight_pos K))
  refine ⟨h,hh,?_⟩
  filter_upwards [metric] with ω met
  filter_upwards [met,eventually_gt_atTop (0:ℕ)] with n hn pos
  apply lt_of_le_of_lt (le_trans (measureReal_mono (μ:=Q n) ?_) (osc n pos ω K)) hp
  rintro v ⟨t,s,near,ex⟩
  exact ⟨t,s,hn t s near,lt_trans hr ex⟩

/-- On the continuous-outcome threshold interval, the centered Gaussian
multiplier score is conditionally equicontinuous both in the threshold
and in its finite-dimensional nuisance parameter. -/
theorem gaussian_score_equicontinuity (μ : Measure O) (P : Measure W) [IsProbabilityMeasure P]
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
    ∃ h > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      let f := observedScore X a b D Y n ω
      (Q n).real {v | ∃ t s, nearby h t s ∧
        ε < |projection (f t) (w n) v-projection (f s) (w n) v|} < α := by
  apply score_metric_transfer μ P X ind iid law d a b D Y hD hY L B M hL hB hM coeff bound
    stripBound Q (fun n v => projection v (w n)) _ hε hα
  intro n hn ω K
  exact gaussian_score_oscillation (Q n) hn (w n) (hw n) (hi n) (hG n) d
    (fun x i => a x (X i.val ω)) (fun x i => b x (X i.val ω))
    (dataSet X D n ω) (dataOutcome X Y n ω) L B hL hB
    (fun x z hx hz e he ne i => coeff x z hx hz e he ne (X i.val ω))
    (fun x hx i hi => bound x hx (X i.val ω) hi) K

/-- Any random projection satisfying the verified sub-Gaussian edge and
pathwise approximation bounds has the same conditional limit modulus. -/
theorem controlled_score_equicontinuity (μ : Measure O) (P : Measure W) [IsProbabilityMeasure P]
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
    ∃ h > (0:ℝ), ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      let f := observedScore X a b D Y n ω
      (Q n).real {v | ∃ t s, nearby h t s ∧
        ε < |Z n (f t) v - Z n (f s) v|} < α := by
  apply score_metric_transfer μ P X ind iid law d a b D Y hD hY L B M hL hB hM coeff bound
    stripBound Q Z _ hε hα
  intro n hn ω K
  exact projection_score_oscillation (Q n) hn (Z n) (control n hn) d
    (fun x i => a x (X i.val ω)) (fun x i => b x (X i.val ω))
    (dataSet X D n ω) (dataOutcome X Y n ω) L B hL hB
    (fun x z hx hz e he ne i => coeff x z hx hz e he ne (X i.val ω))
    (fun x hx i hi => bound x hx (X i.val ω) hi) K

end DRSelection.FCLT.Chaining
