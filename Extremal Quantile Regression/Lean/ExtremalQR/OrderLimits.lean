import ExtremalQR.RareCounts
import ExtremalQR.BinomialCount
import ExtremalQR.TailQuantiles

/-!
# The noninteger-rank law for an intercept-only quantile

An intercept-only sample quantile of noninteger rank is no greater than a cutoff precisely
when the count below that cutoff reaches the next integer. On an independent row the count is
binomial. Its Poisson limit identifies the distribution of every fixed noninteger rank.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace ExtremalQR.OrderLimits

/-- The survival probability of the `(r+1)`st Poisson arrival equals the probability of at
most `r` arrivals. The complementary finite sum is the Erlang distribution function on
nonnegative intensities. -/
noncomputable def arrivalCDF (r : ℕ) (Λ : ℝ) : ℝ :=
  1 - ∑ j ∈ Finset.range (r + 1), Λ^j / j.factorial * Real.exp (-Λ)

/-- If the expected count at a moving cutoff converges to `Λ`, the limiting regression
quantile is below that cutoff with probability `arrivalCDF r Λ`. The result allows
arbitrary row-wise independent observations with equal probabilities at the specified
cutoff. It also allows ties. -/
theorem quantile_at_rare_cutoff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (cut p τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) (r : ℕ) {k Λ : ℝ}
    (hk₀ : (r : ℝ) < k) (hk₁ : k < (r : ℝ) + 1)
    (hrank : Tendsto (fun n => τ n * (n : ℝ)) atTop (𝓝 k))
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 Λ))
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) μ)
    (hmarg : ∀ n i, μ.real (Y n i ⁻¹' Iic (cut n)) = p n)
    (hmin : ∀ n ω z, ∑ i, Extreme.checkLoss (τ n) (Y n i ω - b n ω) ≤
        ∑ i, Extreme.checkLoss (τ n) (Y n i ω - z)) :
    Tendsto (fun n => μ.real {ω | b n ω ≤ cut n}) atTop (𝓝 (arrivalCDF r Λ)) := by
  apply (tendsto_const_nhds.sub (RareCounts.binomial_lower_tail_limit hp r)).congr'
  filter_upwards [hrank.eventually_const_lt hk₀, hrank.eventually_lt_const hk₁] with n hn₀ hn₁
  classical
  let A := Iic (cut n)
  let N := fun ω => (PointProcess.hitIndices (Y n) A ω).card
  have hcount (ω : Ω) : b n ω ≤ cut n ↔ r + 1 ≤ N ω := by
    apply Extreme.optimizer_le_iff_count Finset.univ (fun i => Y n i ω) (τ n) r (b n ω) (cut n)
    · simpa using hn₀
    · simpa using hn₁
    · simpa using hmin n ω
  have heq : {ω | b n ω ≤ cut n} = {ω | N ω ≤ r}ᶜ := by
    ext ω
    change b n ω ≤ cut n ↔ ¬N ω ≤ r
    rw [hcount]
    omega
  have hmeas : MeasurableSet {ω | N ω ≤ r} := by
    exact PointProcess.measurableSet_count_le (Y n) A measurableSet_Iic (hm n) r
  rw [heq, measureReal_compl hmeas, measureReal_univ_eq_one]
  exact congrArg (fun a : ℝ => 1 - a)
    (PointProcess.iid_count_le_probability μ (Y n) A measurableSet_Iic (hm n) (hi n)
      (p n) (hmarg n) r).symm

/-- At every threshold in a tail chart, the intercept-only quantile normalized by (4.2) has
the CDF of a Poisson arrival evaluated at the limiting mean count. The chart's shape is
the identity in the Gumbel case and a signed power transformation in the other two cases. -/
theorem normalized_chart_rank_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) (r : ℕ) {k K : ℝ} {F G : ℝ → ℝ}
    (hk₀ : (r : ℝ) < k) (hk₁ : k < (r : ℝ) + 1)
    (hrank : Tendsto (fun n => τ n * (n : ℝ)) atTop (𝓝 k))
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) μ)
    (marg : ∀ n i t, μ.real (Y n i ⁻¹' Iic t) = G t)
    (C : TailQuantiles.TailChart ℕ atTop F)
    (hp : ∀ᶠ n : ℕ in atTop, C.p n = (n : ℝ)⁻¹) (tail : C.TailRatio G K)
    (hmin : ∀ n ω z, ∑ i, Extreme.checkLoss (τ n) (Y n i ω - b n ω) ≤
        ∑ i, Extreme.checkLoss (τ n) (Y n i ω - z)) (s : ℝ) :
    Tendsto (fun n => μ.real {ω | (b n ω - C.center n) / C.scale n ≤ C.shape s})
      atTop (𝓝 (arrivalCDF r (K * Real.exp s))) := by
  let cut n := C.center n + C.scale n * C.shape s
  have h := quantile_at_rare_cutoff Y cut (fun n => G (cut n)) τ b r hk₀ hk₁ hrank
    (C.poissonIntensity (fun n : ℕ => (n : ℝ)) hp tail s) hm hi (fun n i => marg n i _) hmin
  apply h.congr'
  filter_upwards [C.scale_pos] with n hn
  apply congrArg μ.real
  ext ω
  change b n ω ≤ C.center n + C.scale n * C.shape s ↔
    (b n ω - C.center n) / C.scale n ≤ C.shape s
  rw [div_le_iff₀ hn, mul_comm (C.shape s)]
  constructor <;> intro hy <;> linarith

/-- In (4.10) the centered statistic is the sample quantile minus the population quantile at
the same probability. In a general chart its limiting shift is
`shape (log k - log K)`. The quantile-cut hypothesis permits jumps in the parent CDF. -/
theorem centered_chart_rank_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) (r : ℕ) {k K : ℝ} {F G : ℝ → ℝ}
    (hk₀ : (r : ℝ) < k) (hk₁ : k < (r : ℝ) + 1) (hK : 0 < K)
    (hrank : Tendsto (fun n => τ n * (n : ℝ)) atTop (𝓝 k))
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) μ)
    (marg : ∀ n i t, μ.real (Y n i ⁻¹' Iic t) = G t)
    (C : TailQuantiles.TailChart ℕ atTop F)
    (hp : ∀ᶠ n : ℕ in atTop, C.p n = (n : ℝ)⁻¹) (tail : C.TailRatio G K)
    (u : ℕ → ℝ) (hcut : ∀ᶠ n in atTop, Inversion.QuantileCut G (τ n) (u n))
    (hmin : ∀ n ω z, ∑ i, Extreme.checkLoss (τ n) (Y n i ω - b n ω) ≤
        ∑ i, Extreme.checkLoss (τ n) (Y n i ω - z)) (s : ℝ) :
    Tendsto (fun n => μ.real {ω | (b n ω - u n) / C.scale n ≤
        C.shape s - C.shape (Real.log k - Real.log K)})
      atTop (𝓝 (arrivalCDF r (K * Real.exp s))) := by
  let η := C.shape (Real.log k - Real.log K)
  have hk : 0 < k := lt_of_le_of_lt (Nat.cast_nonneg _) hk₀
  have hq : ∀ᶠ n : ℕ in atTop, Inversion.QuantileCut G
      ((τ n * (n : ℝ)) * C.p n) (u n) := by
    filter_upwards [hp, hcut, eventually_ge_atTop 1] with n hn hτ hn1
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simpa [hn, mul_assoc, hn'] using hτ
  have hshift := C.multiple hK hk tail hrank hq
  have hy : Tendsto (fun n => (C.shape s - η) + (u n - C.center n) / C.scale n)
      atTop (𝓝 (C.shape s)) := by
    simpa [η] using (tendsto_const_nhds (x := C.shape s - η)).add hshift
  have hcont : Continuous (fun z : ℝ => arrivalCDF r (K * Real.exp z)) := by
    unfold arrivalCDF
    fun_prop
  have h := Nonregression.chart_moving_threshold
    (D := fun n t => μ.real {ω | (b n ω - C.center n) / C.scale n ≤ t})
    (fun n a b hab => measureReal_mono (fun _ hu => hu.trans hab)) C.mono
    (normalized_chart_rank_cdf Y τ b r hk₀ hk₁ hrank hm hi marg C hp tail hmin)
    hcont.continuousAt hy
  exact h.congr fun n => by
    apply congrArg μ.real
    ext ω
    change (b n ω - C.center n) / C.scale n ≤
      C.shape s - η + (u n - C.center n) / C.scale n ↔
      (b n ω - u n) / C.scale n ≤ C.shape s - η
    simp only [sub_div]
    constructor <;> intro hval <;> linarith only [hval]

/-- At a primitive extreme-value cutoff, the baseline CDF ratio `h` and the tail equivalence
constant `K` give the intensity `K*h`. Applying the binomial calculation yields the
intercept-only quantile limit from the tail-domain tests, including discontinuous parent
distributions satisfying those tests. -/
theorem domain_noninteger_rank_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) (r : ℕ) {k : ℝ}
    (hk₀ : (r : ℝ) < k) (hk₁ : k < (r : ℝ) + 1)
    (hrank : Tendsto (fun n => τ n * (n : ℝ)) atTop (𝓝 k))
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) μ)
    {e : Classification.Endpoint} {F G : ℝ → ℝ} (D : TailQuantiles.Domain e F)
    (ref : Classification.Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, Inversion.QuantileCut F (n : ℝ)⁻¹ (q n))
    (marg : ∀ n i t, μ.real (Y n i ⁻¹' Iic t) = G t)
    {K h : ℝ} (w : ℝ → ℝ) (hpos : 0 < h)
    (tail : Tendsto (fun z => F (w z) / F z) e.filter (𝓝 h))
    (eqv : Tendsto (fun z => G z / F z) e.filter (𝓝 K))
    (hmin : ∀ n ω z, ∑ i, Extreme.checkLoss (τ n) (Y n i ω - b n ω) ≤
        ∑ i, Extreme.checkLoss (τ n) (Y n i ω - z)) :
    Tendsto (fun n => μ.real {ω | b n ω ≤ w (q n)}) atTop (𝓝 (arrivalCDF r (K*h))) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (0 : ℝ) < (n : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have intensity := D.intensityAtTest ref hp hq (fun n : ℕ => (n : ℝ))
    (Filter.Eventually.of_forall fun _ => rfl) w hpos tail eqv
  exact quantile_at_rare_cutoff Y (fun n => w (q n)) (fun n => G (w (q n))) τ b r
    hk₀ hk₁ hrank intensity hm hi (fun n i => marg n i _) hmin


/-- For the uniform parent distribution, `n` is exactly the scaling in (4.2). At every
threshold the limiting distribution is that of the `(r+1)`st exponential arrival. -/
theorem uniform_noninteger_rank_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) (r : ℕ) {k : ℝ}
    (hk₀ : (r : ℝ) < k) (hk₁ : k < (r : ℝ) + 1)
    (hrank : Tendsto (fun n => τ n * (n : ℝ)) atTop (𝓝 k))
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) μ)
    (hu : ∀ n i, μ.map (Y n i) = volume.restrict (Ioc (0 : ℝ) 1))
    (hmin : ∀ n ω z, ∑ i, Extreme.checkLoss (τ n) (Y n i ω - b n ω) ≤
        ∑ i, Extreme.checkLoss (τ n) (Y n i ω - z)) (x : ℝ) :
    Tendsto (fun n : ℕ => μ.real {ω | (n : ℝ) * b n ω ≤ x})
      atTop (𝓝 (arrivalCDF r (max x 0))) := by
  let p : ℕ → ℝ := fun n => 1 - max (1 - max (x / n) 0) 0
  have hp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 (max x 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x,
      eventually_ge_atTop 1] with n hn hn1
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    by_cases hx : 0 ≤ x
    · have hq : 0 ≤ x / n := div_nonneg hx hpos.le
      have hle : 0 ≤ 1 - x / n := sub_nonneg.mpr ((div_le_one hpos).mpr hn)
      simp only [p, max_eq_left hx, max_eq_left hq, max_eq_left hle, sub_sub_cancel]
      field_simp
    · have hq : x / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hpos.le
      simp [p, max_eq_right hq, max_eq_right (le_of_not_ge hx)]
  have hmarg (n : ℕ) (i : Fin n) : μ.real (Y n i ⁻¹' Iic (x / n)) = p n := by
    have hset : Y n i ⁻¹' Iic (x / n) = (Y n i ⁻¹' Ioi (x / n))ᶜ := by ext; simp
    rw [hset, measureReal_compl ((hm n i) measurableSet_Ioi), measureReal_univ_eq_one,
      Nonregression.uniform_survival (hm n i) (hu n i)]
  have h := quantile_at_rare_cutoff Y (fun n => x / (n : ℝ)) p τ b r hk₀ hk₁ hrank hp hm hi hmarg hmin
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply congrArg μ.real
  ext ω
  change b n ω ≤ x / n ↔ (n : ℝ) * b n ω ≤ x
  rw [le_div_iff₀ hpos, mul_comm]

/-- Centering a uniform sample quantile at its population value shifts the limiting arrival
by the limiting rank `k`. -/
theorem uniform_centered_noninteger_rank_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (τ : ℕ → ℝ) (b : ℕ → Ω → ℝ) (r : ℕ) {k : ℝ}
    (hk₀ : (r : ℝ) < k) (hk₁ : k < (r : ℝ) + 1)
    (hrank : Tendsto (fun n => τ n * (n : ℝ)) atTop (𝓝 k))
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) μ)
    (hu : ∀ n i, μ.map (Y n i) = volume.restrict (Ioc (0 : ℝ) 1))
    (hmin : ∀ n ω z, ∑ i, Extreme.checkLoss (τ n) (Y n i ω - b n ω) ≤
        ∑ i, Extreme.checkLoss (τ n) (Y n i ω - z)) (x : ℝ) :
    Tendsto (fun n : ℕ => μ.real {ω | (n : ℝ) * (b n ω - τ n) ≤ x})
      atTop (𝓝 (arrivalCDF r (max (x+k) 0))) := by
  have hcont : Continuous (fun t : ℝ => arrivalCDF r (max t 0)) := by
    unfold arrivalCDF
    fun_prop
  have h := Nonregression.tendsto_moving_threshold
    (D := fun n t => μ.real {ω | (n : ℝ) * b n ω ≤ t})
    (fun n a b hab => measureReal_mono (fun _ hu => hu.trans hab))
    (uniform_noninteger_rank_cdf Y τ b r hk₀ hk₁ hrank hm hi hu hmin)
    hcont.continuousAt (tendsto_const_nhds.add hrank : Tendsto (fun n => x + τ n * (n : ℝ))
      atTop (𝓝 (x + k)))
  exact h.congr fun n => by
    apply congrArg μ.real
    ext ω
    change (n : ℝ) * b n ω ≤ x + τ n * n ↔ (n : ℝ) * (b n ω - τ n) ≤ x
    rw [mul_sub, mul_comm _ (τ n)]
    exact sub_le_iff_le_add.symm

end ExtremalQR.OrderLimits
