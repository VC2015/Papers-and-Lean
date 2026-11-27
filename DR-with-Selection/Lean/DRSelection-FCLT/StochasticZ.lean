import UniformZ
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
For each sample size, evaluate events under the outer measure of the data
law. This accommodates suprema over uncountable classes without requiring
their measurability. The law may vary with sample size. For probability
measures μₙ, use their underlying outer measures μₙ.toOuterMeasure.
-/

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction ENNReal NNReal

namespace DRSelection.StochasticZ

variable {A Ω : Type*}

/-- A set of sample-size and sample pairs is eventual if its complement at
sample size n has outer probability tending to zero. -/
noncomputable def outerFilter (l : Filter A) (μ : A → OuterMeasure Ω) : Filter (A × Ω) where
  sets := {s | ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ n in l, μ n {ω | (n,ω) ∉ s} ≤ (δ : ℝ≥0∞)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst δ hδ
    filter_upwards [hs δ hδ] with n hn
    have sub : {ω | (n,ω) ∉ t} ⊆ {ω | (n,ω) ∉ s} := fun _ hω h => hω (hst h)
    exact (measure_mono sub).trans hn
  inter_sets := by
    intro s t hs ht δ hδ
    filter_upwards [hs (δ/2) (half_pos hδ), ht (δ/2) (half_pos hδ)] with n h₁ h₂
    have sub : {ω | (n,ω) ∉ s ∩ t} ⊆ {ω | (n,ω) ∉ s} ∪ {ω | (n,ω) ∉ t} := by
      intro ω h
      exact not_and_or.mp h
    calc
      _ ≤ _ := measure_mono sub
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add h₁ h₂
      _ = (δ : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_halves]

/-- An upper-tail bound uniform in large samples is the usual Oₚ(1)
condition for nonnegative quantities such as norms. -/
noncomputable def OuterBounded (l : Filter A) (μ : A → OuterMeasure Ω) (X : A × Ω → ℝ) : Prop :=
  ∀ δ : ℝ≥0, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in l, μ n {ω | M < X (n,ω)} ≤ (δ : ℝ≥0∞)

/-- Metric convergence for the outer-probability filter is exactly a tail
bound for the distance from the limit, at every positive tolerance. -/
theorem tendsto_outer_iff {H : Type*} [PseudoMetricSpace H] (l : Filter A)
    (μ : A → OuterMeasure Ω) (f : A × Ω → H) (x : H) :
    Tendsto f (outerFilter l μ) (𝓝 x) ↔ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0, 0 < δ →
      ∀ᶠ n in l, μ n {ω | ε ≤ dist (f (n,ω)) x} ≤ (δ : ℝ≥0∞) := by
  rw [Metric.tendsto_nhds]
  simp only [outerFilter, Filter.Eventually, Filter.mem_mk, Set.mem_setOf_eq, not_lt]

private theorem outer_union_bound (m : OuterMeasure Ω) {s t u : Set Ω} (δ : ℝ≥0)
    (hs : s ⊆ t ∪ u) (ht : m t ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞))
    (hu : m u ≤ ((δ / 2 : ℝ≥0) : ℝ≥0∞)) : m s ≤ (δ : ℝ≥0∞) := by
  calc
    m s ≤ m (t ∪ u) := measure_mono hs
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add ht hu
    _ = _ := by rw [← ENNReal.coe_add, add_halves]

/-- An affine bound that holds with outer probability tending to one
transfers stochastic boundedness to the dominated quantity. -/
theorem outerBounded_of_control (l : Filter A) (μ : A → OuterMeasure Ω)
    {X Y : A × Ω → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (control : ∀ᶠ p in outerFilter l μ, X p ≤ c * (Y p + d))
    (tight : OuterBounded l μ Y) : OuterBounded l μ X := by
  intro δ hδ
  obtain ⟨M,hM,hY⟩ := tight (δ/2) (half_pos hδ)
  refine ⟨c*(M+d), mul_nonneg hc (add_nonneg hM hd), ?_⟩
  have hX := control (δ/2) (half_pos hδ)
  filter_upwards [hX,hY] with n hx hy
  refine outer_union_bound (μ n) δ ?_ hx hy
  intro ω hω
  by_cases h : X (n,ω) ≤ c * (Y (n,ω) + d)
  · right
    change M < Y (n,ω)
    by_contra! hbad
    exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hbad _) hc))) hω
  · exact Or.inl h

/-- A quantity vanishing in outer probability times a stochastically
bounded nonnegative quantity vanishes in outer probability. -/
theorem small_mul_outerBounded (l : Filter A) (μ : A → OuterMeasure Ω)
    (f X : A × Ω → ℝ) (hf : Tendsto f (outerFilter l μ) (𝓝 0))
    (hf0 : ∀ p, 0 ≤ f p) (hX0 : ∀ p, 0 ≤ X p) (hX : OuterBounded l μ X) :
    Tendsto (fun p => f p * X p) (outerFilter l μ) (𝓝 0) := by
  rw [tendsto_outer_iff]
  intro ε hε δ hδ
  obtain ⟨M,hM,hXM⟩ := hX (δ/2) (half_pos hδ)
  have hM' : 0 < M+1 := by linarith
  have hs := hf.eventually_lt_const (div_pos hε hM')
  have hprob := hs (δ/2) (half_pos hδ)
  filter_upwards [hprob,hXM] with n hfM hxM
  refine outer_union_bound (μ n) δ ?_ hfM hxM
  intro ω h
  by_cases hsmall : f (n,ω) < ε / (M+1)
  · right
    change M < X (n,ω)
    by_contra! hbound
    change ε ≤ dist (f (n,ω)*X (n,ω)) 0 at h
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (hf0 _) (hX0 _))] at h
    have h₁ := (lt_div_iff₀ hM').mp hsmall
    have h₂ := mul_le_mul_of_nonneg_left (show X (n,ω) ≤ M+1 by linarith) (hf0 (n,ω))
    linarith
  · exact Or.inl hsmall


open UniformZ

variable {I E F : Type*} [TopologicalSpace I]
variable [NormedAddCommGroup E] [NormedAddCommGroup F]


/-- Stochastic equicontinuity lets the neighborhood radius depend on both
the score tolerance and the allowed probability of failure. Uniform
consistency then controls the oscillation at the random fitted path. -/
theorem fitted_score_oscillation (l : Filter A) (μ : A → OuterMeasure Ω)
    (population : (I →ᵇ E) → (I →ᵇ F)) (empirical : A × Ω → (I →ᵇ E) → (I →ᵇ F)) (truth : (I →ᵇ E)) (fit : A × Ω → (I →ᵇ E))
    (scale : A → ℝ) (nonneg : ∀ n, 0 ≤ scale n)
    (consistent : Tendsto fit (outerFilter l μ) (𝓝 truth))
    (equicont : ∀ ε : ℝ, 0 < ε → ∀ α : ℝ≥0, 0 < α → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in l, μ n {ω | ∃ f : (I →ᵇ E), ‖f-truth‖ < r ∧
        ε ≤ scale n * ‖oscillation population (empirical (n,ω)) f truth‖} ≤ (α : ℝ≥0∞)) :
    Tendsto (fun p : A × Ω => scale p.1 * ‖oscillation population (empirical p) (fit p) truth‖)
      (outerFilter l μ) (𝓝 0) := by
  rw [tendsto_outer_iff]
  intro ε hε δ hδ
  obtain ⟨r,hr,hosc⟩ := equicont ε hε (δ/2) (half_pos hδ)
  have hfit := (tendsto_outer_iff l μ fit truth).mp consistent r hr (δ/2) (half_pos hδ)
  filter_upwards [hfit,hosc] with n h₁ h₂
  refine outer_union_bound (μ n) δ ?_ h₁ h₂
  intro ω h
  by_cases hb : r ≤ dist (fit (n,ω)) truth
  · exact Or.inl hb
  · right
    refine ⟨fit (n,ω),by simpa only [dist_eq_norm] using lt_of_not_ge hb,?_⟩
    change ε ≤ dist (scale n * ‖oscillation population (empirical (n,ω)) (fit (n,ω)) truth‖) 0 at h
    rwa [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (nonneg n) (norm_nonneg _))] at h

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- The normalized estimation error is stochastically bounded and the
normalized error in its influence-function expansion tends to zero in outer
probability. Only stochastic boundedness of the score at the truth is needed. -/
theorem stochastic_expansion (l : Filter A) (μ : A → OuterMeasure Ω)
    (population : (I →ᵇ E) → (I →ᵇ F)) (empirical : A × Ω → (I →ᵇ E) → (I →ᵇ F)) (truth : (I →ᵇ E)) (fit : A × Ω → (I →ᵇ E))
    (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (K : (I →ᵇ F) →L[ℝ] (I →ᵇ E)) (inverse : Function.LeftInverse K J)
    (root : population truth = 0) (derivative : HasFDerivAt population J truth)
    (consistent : Tendsto fit (outerFilter l μ) (𝓝 truth))
    (scale : A → ℝ) (nonneg : ∀ n, 0 ≤ scale n)
    (scoreTight : OuterBounded l μ (fun p => scale p.1 * ‖empirical p truth‖))
    (rootError : Tendsto (fun p : A × Ω => scale p.1 * ‖empirical p (fit p)‖)
      (outerFilter l μ) (𝓝 0))
    (equicont : ∀ ε : ℝ, 0 < ε → ∀ α : ℝ≥0, 0 < α → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in l, μ n {ω | ∃ f : (I →ᵇ E), ‖f-truth‖ < r ∧
        ε ≤ scale n * ‖oscillation population (empirical (n,ω)) f truth‖} ≤ (α : ℝ≥0∞)) :
    OuterBounded l μ (fun p => scale p.1 * ‖fit p - truth‖) ∧
    Tendsto (fun p : A × Ω => scale p.1 • (fit p-truth + K (empirical p truth)))
      (outerFilter l μ) (𝓝 0) := by
  let L := outerFilter l μ
  obtain ⟨η,hη,hηpos,taylor⟩ := relative_jacobian_error population J truth fit derivative consistent
  let err p := ‖empirical p (fit p)‖ + ‖oscillation population (empirical p) (fit p) truth‖
  have herr : Tendsto (fun p : A × Ω => scale p.1 * err p) L (𝓝 0) := by
    have h := fitted_score_oscillation l μ population empirical truth fit scale nonneg consistent equicont
    simpa only [err, mul_add, add_zero] using rootError.add h
  have hsmall : ∀ᶠ p in L, ‖K‖ * η p ≤ 1/2 := by
    have h : Tendsto (fun p => ‖K‖ * η p) L (𝓝 0) := by simpa using hη.const_mul ‖K‖
    exact h.eventually_le_const (by norm_num)
  have rate : OuterBounded l μ (fun p => scale p.1 * ‖fit p-truth‖) := by
    apply outerBounded_of_control l μ (c := 2 * ‖K‖) (d := 1) (by positivity) zero_le_one _ scoreTight
    filter_upwards [hsmall,herr.eventually_le_const zero_lt_one] with p hs he
    have h := estimation_bound population (empirical p) (fit p) truth J K inverse root (taylor p) hs
    calc
      _ ≤ scale p.1 * (2 * ‖K‖ * (‖empirical p truth‖ + err p)) := mul_le_mul_of_nonneg_left h (nonneg _)
      _ = 2 * ‖K‖ * (scale p.1 * ‖empirical p truth‖ + scale p.1 * err p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left he _) (by positivity)
  refine ⟨rate, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hprod := small_mul_outerBounded l μ η (fun p => scale p.1 * ‖fit p-truth‖)
    hη hηpos (fun p => mul_nonneg (nonneg _) (norm_nonneg _)) rate
  have hupper : Tendsto (fun p : A × Ω => ‖K‖ * (scale p.1 * err p + η p *
      (scale p.1 * ‖fit p-truth‖))) L (𝓝 0) := by simpa using (herr.add hprod).const_mul ‖K‖
  apply squeeze_zero (fun _ => norm_nonneg _) _ hupper
  intro p
  rw [norm_smul, Real.norm_of_nonneg (nonneg p.1)]
  have h := expansion_bound population (empirical p) (fit p) truth J K inverse root
  calc
    _ ≤ scale p.1 * (‖K‖ * (err p + ‖jacobianError population J (fit p) truth‖)) :=
      mul_le_mul_of_nonneg_left h (nonneg _)
    _ ≤ scale p.1 * (‖K‖ * (err p + η p * ‖fit p-truth‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_left (taylor p) _) (norm_nonneg _)) (nonneg _)
    _ = _ := by ring

/-- With the sampling normalization √n the sup-norm estimation error is
Oₚ(n⁻¹ᐟ²), and the scaled path has first-order term −K applied to the
normalized empirical score at the truth. -/
theorem root_n_expansion (μ : ℕ → OuterMeasure Ω) (population : (I →ᵇ E) → (I →ᵇ F))
    (empirical : ℕ × Ω → (I →ᵇ E) → (I →ᵇ F)) (truth : (I →ᵇ E)) (fit : ℕ × Ω → (I →ᵇ E))
    (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (K : (I →ᵇ F) →L[ℝ] (I →ᵇ E)) (inverse : Function.LeftInverse K J)
    (root : population truth = 0) (derivative : HasFDerivAt population J truth)
    (consistent : Tendsto fit (outerFilter atTop μ) (𝓝 truth))
    (scoreTight : OuterBounded atTop μ (fun p => Real.sqrt p.1 * ‖empirical p truth‖))
    (rootError : Tendsto (fun p : ℕ × Ω => Real.sqrt p.1 * ‖empirical p (fit p)‖)
      (outerFilter atTop μ) (𝓝 0))
    (equicont : ∀ ε : ℝ, 0 < ε → ∀ α : ℝ≥0, 0 < α → ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ f : (I →ᵇ E), ‖f-truth‖ < r ∧
        ε ≤ Real.sqrt n * ‖oscillation population (empirical (n,ω)) f truth‖} ≤ (α : ℝ≥0∞)) :
    OuterBounded atTop μ (fun p => Real.sqrt p.1 * ‖fit p-truth‖) ∧
    Tendsto (fun p : ℕ × Ω => Real.sqrt p.1 • (fit p-truth) + K (Real.sqrt p.1 • empirical p truth))
      (outerFilter atTop μ) (𝓝 0) := by
  obtain ⟨hrate,hexp⟩ := stochastic_expansion atTop μ population empirical truth fit J K inverse
    root derivative consistent (fun n => Real.sqrt n) (fun _ => Real.sqrt_nonneg _) scoreTight
    rootError equicont
  exact ⟨hrate,by simpa only [smul_add, map_smul] using hexp⟩

end DRSelection.StochasticZ
