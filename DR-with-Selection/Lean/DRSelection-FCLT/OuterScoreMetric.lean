import ScoreMetric
import OuterScoreULLN

/-! Finite measurable bracket endpoints control the outer data probability
of the selected-rank error. The deterministic rank comparison then controls
the empirical distance even if the score class has an uncountable index. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets DRSelection.StochasticZ

theorem selected_rank_outer {O W : Type*} [MeasurableSpace O] [MeasurableSpace W]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P]
    (X : ℕ → O → W) (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (iid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (D : Set W) (Y : W → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (M : ℝ) (hM : 0 ≤ M)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ p in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ y ∈ Icc (0:ℝ) 1,
      |dataRank X D Y p.1 p.2 y-rank P D Y y| < e := by
  let a := fun (_ : Fin 0 → ℝ) (_ : W) => (0:ℝ)
  let b := fun (_ : Fin 0 → ℝ) (_ : W) => (1:ℝ)
  have out := uniform_score_outer_law μ P X ind iid law 0 a b D Y hD hY 0 1 M le_rfl
    zero_le_one hM (by intros; simp [a,b]) (by intros; simp [b])
    stripBound (fun _ => ⟨measurable_const,measurable_const⟩) (fun _ => ⟨integrable_const _,integrable_const _⟩)
  filter_upwards [out e he] with p hp y hy
  simpa only [a,b,rank_integral P D Y y hD hY,dataRank_average] using
    hp 0 (fun i => Fin.elim0 i) y hy

/-- An eventual outer-filter property implies convergence of the actual
outer probabilities of its bad sections. The sections need no measurability
assumption. -/
theorem outer_bad_zero {O : Type*} [MeasurableSpace O] (μ : Measure O) [IsProbabilityMeasure μ]
    (good : ℕ → O → Prop) (hg : ∀ᶠ p in outerFilter atTop (fun _ => μ.toOuterMeasure), good p.1 p.2) :
    Tendsto (fun n => μ.real {ω | ¬good n ω}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ : ℝ≥0 := ⟨ε/2,(half_pos hε).le⟩
  have hδ : 0 < δ := half_pos hε
  filter_upwards [hg δ hδ] with n hn
  change μ {ω | ¬good n ω} ≤ (δ : ℝ≥0∞) at hn
  have hreal := ENNReal.toReal_mono (ENNReal.coe_ne_top : (δ : ℝ≥0∞) ≠ ⊤) hn
  change μ.real {ω | ¬good n ω} ≤ (δ : ℝ) at hreal
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hreal.trans_lt (half_lt_self hε)

theorem eventually_positive_size {O : Type*} [MeasurableSpace O] (μ : Measure O) :
    ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), 0 < p.1 := by
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [hn]

end DRSelection.FCLT.Chaining
