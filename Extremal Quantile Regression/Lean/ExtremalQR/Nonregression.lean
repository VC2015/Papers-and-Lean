import ExtremalQR.Extreme
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# The first extreme order statistic

For uniform observations on the unit interval, the quantile function is the identity. Hence
equation (4.2) gives the exact normalization `T`, and the limiting first Poisson arrival in
Theorem 4.1 has law `Exp(1)`. We prove convergence of the distribution function at every real
threshold, both before and after centering at the population quantile. Writing the sample size as `n + 1` keeps the minimum defined for every index.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace ExtremalQR.Nonregression

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The minimum of the first `n+1` observations. -/
noncomputable def firstOrder (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).inf' (by simp) (fun i => X i ω)

omit [MeasurableSpace Ω] in
private theorem firstOrder_event (n : ℕ) (s : ℝ) :
    {ω | s < firstOrder X n ω} = ⋂ i ∈ Finset.range (n + 1), X i ⁻¹' Ioi s := by
  ext ω
  simp [firstOrder, Finset.lt_inf'_iff]

/-- All observations exceed a threshold exactly when their minimum does. Independence then
turns the probability of that intersection into a product of the marginal probabilities. -/
theorem firstOrder_survival (hi : iIndepFun X μ) (n : ℕ) (s : ℝ) :
    μ.real {ω | s < firstOrder X n ω} =
    ∏ i ∈ Finset.range (n + 1), μ.real (X i ⁻¹' Ioi s) := by
  rw [firstOrder_event, measureReal_def,
    hi.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_Ioi), ENNReal.toReal_prod]
  rfl

/-- The marginal model specifies the uniform law by its density one on `(0,1]`. The length
of the interval remaining above a threshold gives the survival probability, including
thresholds outside the support. -/
theorem uniform_survival {Y : Ω → ℝ} (hm : Measurable Y)
    (hu : μ.map Y = volume.restrict (Ioc (0 : ℝ) 1)) (t : ℝ) :
    μ.real (Y ⁻¹' Ioi t) = max (1 - max t 0) 0 := by
  have hs : Ioi t ∩ Ioc (0 : ℝ) 1 = Ioc (max t 0) 1 := by
    ext x
    simp [max_lt_iff, and_assoc]
  rw [measureReal_def, ← Measure.map_apply hm measurableSet_Ioi, hu,
    Measure.restrict_apply measurableSet_Ioi, hs, Real.volume_Ioc]
  exact ENNReal.toReal_ofReal'

omit [MeasurableSpace Ω] in
private theorem scaled_event (n : ℕ) (x : ℝ) :
    {ω | x < (n + 1 : ℕ) * firstOrder X n ω} =
      {ω | x / (n + 1 : ℕ) < firstOrder X n ω} := by
  ext ω
  change x < (n + 1 : ℕ) * firstOrder X n ω ↔ x / (n + 1 : ℕ) < firstOrder X n ω
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ)), mul_comm (firstOrder X n ω)]

/-- This identity gives the full finite-sample survival function of the scaled minimum.
For a threshold between zero and the sample size it is `(1 - x / T) ^ T`. -/
theorem uniform_scaled_survival (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hu : ∀ i, μ.map (X i) = volume.restrict (Ioc (0 : ℝ) 1)) (n : ℕ) (x : ℝ) :
    μ.real {ω | x < (n + 1 : ℕ) * firstOrder X n ω} =
      (max (1 - max (x / (n + 1 : ℕ)) 0) 0) ^ (n + 1) := by
  rw [scaled_event, firstOrder_survival hi]
  simp [uniform_survival (hm _) (hu _)]

/-- For independent uniform observations, the distribution function of the scaled first order
statistic converges at every threshold to the distribution function of a unit exponential.
This is the intercept-only, first-rank case of the uncentered limit in (4.9). -/
theorem uniform_firstOrder_cdf_limit [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hu : ∀ i, μ.map (X i) = volume.restrict (Ioc (0 : ℝ) 1)) (x : ℝ) :
    Tendsto (fun n : ℕ => μ.real {ω | (n + 1 : ℕ) * firstOrder X n ω ≤ x})
      atTop (𝓝 (exponentialCDFReal 1 x)) := by
  have hc (n : ℕ) :
      μ.real {ω | (n + 1 : ℕ) * firstOrder X n ω ≤ x} =
      1 - (max (1 - max (x / (n + 1 : ℕ)) 0) 0) ^ (n + 1) := by
    have he : {ω | (n + 1 : ℕ) * firstOrder X n ω ≤ x} =
        {ω | x < (n + 1 : ℕ) * firstOrder X n ω}ᶜ := by ext; simp
    have hmeas : MeasurableSet {ω | x < (n + 1 : ℕ) * firstOrder X n ω} := by
      rw [scaled_event, firstOrder_event]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (hm i) measurableSet_Ioi
    rw [he, measureReal_compl hmeas, uniform_scaled_survival hm hi hu]
    simp
  simp_rw [hc]
  rw [exponentialCDFReal_eq (by norm_num : (0 : ℝ) < 1)]
  by_cases hx : 0 ≤ x
  · rw [if_pos hx, one_mul]
    have h : Tendsto (fun n : ℕ => (1 + (-x) / (n + 1 : ℕ)) ^ (n + 1))
        atTop (𝓝 (Real.exp (-x))) :=
      (tendsto_one_plus_div_pow_exp (-x)).comp (tendsto_add_atTop_nat 1)
    apply (tendsto_const_nhds.sub h).congr'
    have hg : ∀ᶠ n : ℕ in atTop, x ≤ (n + 1 : ℕ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop x
    filter_upwards [hg] with n hn
    have hn' : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hr := div_nonneg hx hn'.le
    have hs : 0 ≤ 1 - x / (n + 1 : ℕ) := by
      have := (div_le_one hn').mpr hn
      linarith
    rw [max_eq_left hr, max_eq_left hs]
    simp only [Pi.sub_apply, neg_div, sub_eq_add_neg]
  · rw [if_neg hx]
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
    funext n
    have hn : x / (n + 1 : ℕ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (by positivity)
    rw [max_eq_right hn]
    norm_num

/-- When the limiting rank lies between zero and one, every sample regression quantile
eventually equals the minimum. Its distribution therefore has the first Poisson arrival
as its limit. The rank hypothesis is `T τ_T → k`, with `T=n+1`. -/
theorem uniform_regressionQuantile_cdf_limit [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hu : ∀ i, μ.map (X i) = volume.restrict (Ioc (0 : ℝ) 1))
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hrank : Tendsto (fun n => τ n * (n + 1 : ℕ)) atTop (𝓝 k))
    (hmin : ∀ n ω z, ∑ i ∈ Finset.range (n + 1), Extreme.checkLoss (τ n) (X i ω - b n ω) ≤
        ∑ i ∈ Finset.range (n + 1), Extreme.checkLoss (τ n) (X i ω - z)) (x : ℝ) :
    Tendsto (fun n : ℕ => μ.real {ω | (n + 1 : ℕ) * b n ω ≤ x})
      atTop (𝓝 (exponentialCDFReal 1 x)) := by
  apply (uniform_firstOrder_cdf_limit hm hi hu x).congr'
  filter_upwards [hrank.eventually_const_lt hk₀, hrank.eventually_lt_const hk₁] with n hn₀ hn₁
  have heq (ω : Ω) : b n ω = firstOrder X n ω := by
    by_contra hne
    have hcontr := Extreme.first_order_argmin (Finset.range (n + 1)) (by simp) (fun i => X i ω)
      (τ n) (by simpa using hn₀) (by simpa using hn₁) hne
    exact (not_lt_of_ge (hmin n ω (firstOrder X n ω))) hcontr
  simp only [heq]

/-- Pointwise convergence on a strictly increasing family of thresholds extends to moving
thresholds whose limit lies in that family, when the limiting CDF is continuous there. -/
theorem chart_moving_threshold {D : ℕ → ℝ → ℝ} {F shape : ℝ → ℝ}
    (hmono : ∀ n, Monotone (D n)) (hshape : StrictMono shape)
    (hfix : ∀ t, Tendsto (fun n => D n (shape t)) atTop (𝓝 (F t)))
    {t : ℝ} (hcont : ContinuousAt F t) {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 (shape t))) :
    Tendsto (fun n => D n (y n)) atTop (𝓝 (F t)) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hall : ∀ᶠ z in 𝓝[<] t, c < F z :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hc
    have hleft : ∀ᶠ z in 𝓝[<] t, z < t := self_mem_nhdsWithin
    obtain ⟨a, hat, hca⟩ := (hleft.and hall).exists
    filter_upwards [hy.eventually_const_lt (hshape hat), (hfix a).eventually_const_lt hca] with n han hn
    exact hn.trans_le (hmono n han.le)
  · have hall : ∀ᶠ z in 𝓝[>] t, F z < c :=
      (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hc
    have hright : ∀ᶠ z in 𝓝[>] t, t < z := self_mem_nhdsWithin
    obtain ⟨a, hta, hac⟩ := (hright.and hall).exists
    filter_upwards [hy.eventually_lt_const (hshape hta), (hfix a).eventually_lt_const hac] with n hna hn
    exact (hmono n hna.le).trans_lt hn

/-- A continuous limit allows the threshold in a monotone distribution function to vary
with sample size. This also applies to monotone functions other than distribution functions. -/
theorem tendsto_moving_threshold {D : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hmono : ∀ n, Monotone (D n)) (hfix : ∀ t, Tendsto (fun n => D n t) atTop (𝓝 (F t)))
    {t : ℝ} (hcont : ContinuousAt F t) {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => D n (y n)) atTop (𝓝 (F t)) :=
  chart_moving_threshold hmono strictMono_id hfix hcont hy

/-- Centering at the population quantile subtracts `T τ_T` for the uniform law. Thus the
limiting first Poisson arrival is shifted by `-k`, as in (4.10) with tail index `-1`. -/
theorem uniform_centered_regressionQuantile_cdf_limit [IsProbabilityMeasure μ]
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hu : ∀ i, μ.map (X i) = volume.restrict (Ioc (0 : ℝ) 1))
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hrank : Tendsto (fun n => τ n * (n + 1 : ℕ)) atTop (𝓝 k))
    (hmin : ∀ n ω z, ∑ i ∈ Finset.range (n + 1), Extreme.checkLoss (τ n) (X i ω - b n ω) ≤
        ∑ i ∈ Finset.range (n + 1), Extreme.checkLoss (τ n) (X i ω - z)) (x : ℝ) :
    Tendsto (fun n : ℕ => μ.real {ω | (n + 1 : ℕ) * (b n ω - τ n) ≤ x})
      atTop (𝓝 (exponentialCDFReal 1 (x + k))) := by
  have hcont : Continuous (fun z : ℝ => exponentialCDFReal 1 z) := by
    have heq : (fun z : ℝ => exponentialCDFReal 1 z) = fun z => 1 - Real.exp (-(max z 0)) := by
      funext z
      rw [exponentialCDFReal_eq (by norm_num : (0 : ℝ) < 1)]
      by_cases hz : 0 ≤ z
      · simp [hz, max_eq_left hz]
      · simp [hz, max_eq_right (le_of_not_ge hz)]
    rw [heq]
    fun_prop
  have h := tendsto_moving_threshold
    (D := fun n t => μ.real {ω | (n + 1 : ℕ) * b n ω ≤ t})
    (fun n a b hab => measureReal_mono (fun _ hu => hu.trans hab))
    (uniform_regressionQuantile_cdf_limit hm hi hu τ b hk₀ hk₁ hrank hmin)
    hcont.continuousAt (tendsto_const_nhds.add hrank : Tendsto (fun n => x + τ n * (n + 1 : ℕ))
      atTop (𝓝 (x + k)))
  exact h.congr fun n => by
    apply congrArg μ.real
    ext ω
    change (n + 1 : ℕ) * b n ω ≤ x + τ n * (n + 1 : ℕ) ↔ (n + 1 : ℕ) * (b n ω - τ n) ≤ x
    rw [mul_sub, mul_comm _ (τ n)]
    exact sub_le_iff_le_add.symm

end ExtremalQR.Nonregression
