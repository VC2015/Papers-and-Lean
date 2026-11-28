import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Probability.Variance
import Mathlib.Tactic

/-!
# Intermediate regression quantiles

The proof of Theorem 5.1 identifies a Gaussian score, adds a positive quadratic
drift, and takes the minimizer. We verify the deterministic minimization and
its stability under uniform approximation on balls. We also derive the
cross-level score covariance in Lemma 9.6 from nested calibrated events.
-/

open Filter MeasureTheory Set
open scoped Topology Interval

namespace ExtremalQR.Intermediate


/-- Integrating the limiting quantile-density ratio gives the curvature in
(9.46). At tail index zero the limiting density ratio is 1/s. -/
noncomputable def curvature (m ξ : ℝ) : ℝ :=
  if ξ = 0 then Real.log m else (m ^ (-ξ) - 1) / (-ξ)

theorem integral_density_profile {m : ℝ} (hm : 1 < m) (ξ : ℝ) :
    (∫ s in (1 : ℝ)..m, s ^ (-ξ-1)) = curvature m ξ := by
  by_cases hξ : ξ = 0
  · subst ξ
    simp [curvature, Real.rpow_neg_one, integral_inv_of_pos zero_lt_one (zero_lt_one.trans hm)]
  · have he : -ξ-1 ≠ -1 := by intro he; apply hξ; linarith
    have hi : (0:ℝ) ∉ [[(1:ℝ), m]] := not_mem_uIcc_of_lt zero_lt_one (zero_lt_one.trans hm)
    rw [integral_rpow (Or.inr ⟨he, hi⟩)]
    simp [curvature, hξ]

theorem curvature_pos {m : ℝ} (hm : 1 < m) (ξ : ℝ) : 0 < curvature m ξ := by
  rcases lt_trichotomy ξ 0 with h | h | h
  · simp only [curvature, if_neg h.ne]
    exact div_pos (sub_pos.mpr (Real.one_lt_rpow hm (neg_pos.mpr h))) (neg_pos.mpr h)
  · simp [curvature, h, Real.log_pos hm]
  · simp only [curvature, if_neg h.ne']
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hm (neg_neg_of_pos h))) (neg_neg_of_pos h)

/-- Uniform convergence of the density ratios on [1,m] gives convergence of
their integrals to the curvature factor, as in (9.63)–(9.65). -/
theorem integrated_density_ratio_tendsto {m : ℝ} (hm : 1 < m) (ξ : ℝ)
    (D : ℕ → ℝ → ℝ) (hD : ∀ n, IntervalIntegrable (D n) volume 1 m)
    (hreg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc 1 m, |D n s - s^(-ξ-1)| ≤ ε) :
    Tendsto (fun n => ∫ s in (1:ℝ)..m, D n s) atTop (𝓝 (curvature m ξ)) := by
  have hc : ContinuousOn (fun s : ℝ => s^(-ξ-1)) (Icc 1 m) := by
    intro s hs
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans_le hs.1).ne')).continuousWithinAt
  have hIi : IntervalIntegrable (fun s : ℝ => s^(-ξ-1)) volume 1 m := hc.intervalIntegrable_of_Icc hm.le
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hm' : 0 < m-1 := sub_pos.mpr hm
  let δ := ε / (2 * (m-1))
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hm')
  filter_upwards [hreg δ hδ] with n hn
  simp only [Real.dist_eq, ← integral_density_profile hm ξ,
    ← intervalIntegral.integral_sub (hD n) hIi, ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ => D n s - s^(-ξ-1)) (a := 1) (b := m) (C := δ) (by
      intro s hs
      rw [uIoc_of_le hm.le] at hs
      simpa only [Real.norm_eq_abs] using hn s ⟨hs.1.le, hs.2⟩)
  rw [abs_of_pos hm'] at hb
  have hscale : δ * (m-1) = ε / 2 := by dsimp [δ]; field_simp; ring
  exact hb.trans_lt (by rw [hscale]; linarith)

section Quadratic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The limiting criterion in (9.47). The map H takes a vector to a linear
functional. In coordinates it is multiplication by the population Hessian. -/
noncomputable def objective (H : V ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (w : V →ₗ[ℝ] ℝ) (c : ℝ) (z : V) : ℝ :=
  w z + c / 2 * H z z

/-- The solution to the first-order condition. In (9.47) the curvature factor
is c = (1 − m^(-ξ))/ξ, with c = log m at ξ = 0. -/
noncomputable def solution (H : V ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (w : V →ₗ[ℝ] ℝ) (c : ℝ) : V :=
  H.symm ((-c⁻¹) • w)

/-- Completing the square gives the exact excess criterion at every displacement. -/
theorem objective_gap (H : V ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (w : V →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : c ≠ 0) (hsymm : ∀ x y, H x y = H y x) (h : V) :
    objective H w c (solution H w c + h) - objective H w c (solution H w c) =
      c / 2 * H h h := by
  let s := solution H w c
  change objective H w c (s + h) - objective H w c s = _
  have hstat : H s h = -c⁻¹ * w h := by simp [s, solution]
  simp only [objective, map_add, LinearMap.add_apply]
  rw [hsymm h s, hstat]
  field_simp
  ring

/-- The quadratic drift identifies the unique minimizer appearing in Theorem 5.1. -/
theorem objective_unique_min (H : V ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ)) (w : V →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : 0 < c) (hsymm : ∀ x y, H x y = H y x)
    (hpos : ∀ x : V, x ≠ 0 → 0 < H x x) :
    ∀ z, z ≠ solution H w c → objective H w c (solution H w c) < objective H w c z := by
  intro z hz
  have h := objective_gap H w hc.ne' hsymm (z - solution H w c)
  rw [add_sub_cancel] at h
  have hp := mul_pos (half_pos hc) (hpos _ (sub_ne_zero.mpr hz))
  linarith

end Quadratic

section Stability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex objective which exceeds its value at the center on the boundary
of a ball has all its global minimizers strictly inside that ball. -/
theorem minimizer_inside_of_boundary (f : V → ℝ) (hf : ConvexOn ℝ univ f)
    (z x : V) (hx : ∀ y, f x ≤ f y) {r : ℝ} (hr : 0 < r)
    (hb : ∀ y, ‖y - z‖ = r → f z < f y) : ‖x - z‖ < r := by
  by_contra! hout
  have hn : 0 < ‖x - z‖ := hr.trans_le hout
  let t := r / ‖x - z‖
  have ht0 : 0 ≤ t := div_nonneg hr.le hn.le
  have ht1 : t ≤ 1 := (div_le_one hn).2 hout
  let y := (1 - t) • z + t • x
  have hyd : y - z = t • (x - z) := by
    dsimp [y]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hy : ‖y - z‖ = r := by
    rw [hyd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact div_mul_cancel₀ r hn.ne'
  have hc : f y ≤ (1 - t) * f z + t * f x :=
    hf.2 (mem_univ z) (mem_univ x) (sub_nonneg.mpr ht1) ht0 (by ring)
  have htx := mul_le_mul_of_nonneg_left (hx z) ht0
  have hbound := hb y hy
  nlinarith

/-- The sample minimizers converge when convex criteria converge uniformly on
each ball to an objective with a quadratic gap. The proof needs no assumed
bound on the sample minimizers. This is a deterministic step in the
convexity argument after (9.47). -/
theorem argmin_tendsto_of_local_quadratic_limit (F : ℕ → V → ℝ) (Q : V → ℝ)
    (z : V) (x : ℕ → V) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ y, c * ‖y - z‖ ^ 2 ≤ Q y - Q z)
    (hconvex : ∀ n, ConvexOn ℝ univ (F n))
    (hmin : ∀ n y, F n (x n) ≤ F n y)
    (happrox : ∀ r > 0, ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ y : V, ‖y - z‖ ≤ r → |F n y - Q y| < δ) :
    Tendsto x atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro r hr
  have hd : 0 < c * r ^ 2 / 3 := by positivity
  filter_upwards [happrox r hr _ hd] with n hn
  rw [dist_eq_norm]
  apply minimizer_inside_of_boundary (F n) (hconvex n) z (x n) (hmin n) hr
  intro y hy
  have hy' := (abs_lt.mp (hn y hy.le)).1
  have hz' := (abs_lt.mp (hn z (by simpa using hr.le))).2
  have hg := hgap y
  rw [hy] at hg
  linarith

end Stability

section Scores

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The uncentered indicator score for a quantile event. -/
noncomputable def eventHit (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => 1)

/-- Nested events give the covariance p - p q exactly, since the product of
their indicators equals the smaller indicator. The statement holds on every
probability space. -/
theorem nested_score_covariance (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    ∫ ω, (eventHit A ω - μ.real A) * (eventHit B ω - μ.real B) ∂μ =
      μ.real A - μ.real A * μ.real B := by
  let a := μ.real A
  let b := μ.real B
  have hprod (ω : Ω) : eventHit A ω * eventHit B ω = eventHit A ω := by
    by_cases h : ω ∈ A
    · simp [eventHit, h, hAB h]
    · simp [eventHit, h]
  have hexpand (ω : Ω) :
      (eventHit A ω - a) * (eventHit B ω - b) =
        eventHit A ω - b * eventHit A ω - a * eventHit B ω + a*b := by
    linear_combination hprod ω
  have hiA : Integrable (eventHit A) μ := (integrable_const (1 : ℝ)).indicator hA
  have hiB : Integrable (eventHit B) μ := (integrable_const (1 : ℝ)).indicator hB
  change (∫ ω, (eventHit A ω - a) * (eventHit B ω - b) ∂μ) = a - a*b
  simp_rw [hexpand]
  have hiA' : Integrable (fun ω => b * eventHit A ω) μ := hiA.const_mul b
  have hiB' : Integrable (fun ω => a * eventHit B ω) μ := hiB.const_mul a
  have h₁ : Integrable (fun ω => eventHit A ω - b * eventHit A ω) μ := hiA.sub hiA'
  have h₂ : Integrable (fun ω => eventHit A ω - b * eventHit A ω - a * eventHit B ω) μ := h₁.sub hiB'
  rw [integral_add h₂ (integrable_const (a*b)), integral_sub h₁ hiB',
    integral_sub hiA hiA', integral_const_mul, integral_const_mul]
  simp only [eventHit, integral_indicator_const _ hA, integral_indicator_const _ hB, smul_eq_mul, mul_one, one_mul, integral_const,
    measureReal_univ_eq_one, one_smul]
  change a - b * a - a * b + a * b = a - a * b
  ring

/-- Applying the nested-event formula at probabilities τl and τk, then
dividing by the standardization in (9.45), gives the coefficient in (5.8)
as τ tends to zero. The exact numerator is τ min(l,k) − τ² l k. -/
theorem normalized_score_kernel_tendsto {l k : ℝ} (hl : 0 < l) (hk : 0 < k) :
    Tendsto (fun τ : ℝ =>
      (min (τ*l) (τ*k) - (τ*l)*(τ*k)) / (τ*Real.sqrt (l*k)))
      (𝓝[>] 0) (𝓝 (min l k / Real.sqrt (l*k))) := by
  have h : Continuous (fun τ : ℝ => (min l k - τ*l*k) / Real.sqrt (l*k)) := by fun_prop
  have h' : Tendsto (fun τ : ℝ => (min l k - τ*l*k) / Real.sqrt (l*k))
      (𝓝[>] 0) (𝓝 (min l k / Real.sqrt (l*k))) := by
    simpa using (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [← mul_min_of_nonneg _ _ hτ.le]
  have hs : Real.sqrt (l*k) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hl hk)).ne'
  field_simp
  ring

end Scores


section CheckLoss

/-- A threshold crossing contributes the oriented length above the residual. -/
private theorem integral_hit_Ioi_of_le (u : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, eventHit (Ioi u) s) = max (b-u) 0 - max (a-u) 0 := by
  rw [intervalIntegral.integral_of_le hab]
  unfold eventHit
  rw [setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul, mul_one]
  change max (b - max a u) 0 = _
  rcases le_total u a with h | h
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr hab),
      max_eq_left (sub_nonneg.mpr (h.trans hab)), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]

private theorem integral_hit_Ici (u a b : ℝ) :
    (∫ s in a..b, eventHit (Ici u) s) = max (b-u) 0 - max (a-u) 0 := by
  calc
    _ = ∫ s in a..b, eventHit (Ioi u) s := by
      apply intervalIntegral.integral_congr_ae
      have ha : eventHit (Ici u) =ᵐ[volume] eventHit (Ioi u) :=
        indicator_ae_eq_of_ae_eq_set Ioi_ae_eq_Ici.symm
      filter_upwards [ha] with s hs using fun _ => hs
    _ = _ := by
      rcases le_total a b with h | h
      · exact integral_hit_Ioi_of_le u h
      · rw [intervalIntegral.integral_symm, integral_hit_Ioi_of_le u h]; ring

/-- The check loss from (2.4), expressed using its negative-part hinge. -/
noncomputable def checkLoss (τ u : ℝ) : ℝ := τ*u + max (-u) 0

/-- Multiplying the residual by the score recovers (2.4), including at zero. -/
theorem checkLoss_eq_paper (τ u : ℝ) :
    checkLoss τ u = (τ - if u ≤ 0 then 1 else 0) * u := by
  by_cases hu : u ≤ 0
  · simp [checkLoss, hu, max_eq_left (neg_nonneg.mpr hu)]
    ring
  · simp [checkLoss, hu, max_eq_right (neg_nonpos.mpr (le_of_not_ge hu))]

/-- Knight's identity holds pointwise, including at zero, when the score and
the base term in the integral use the same tie convention. -/
theorem knight_identity (τ u v : ℝ) :
    checkLoss τ (u-v) - checkLoss τ u =
      -v * (τ - eventHit (Ici u) 0) +
        ∫ s in (0:ℝ)..v, eventHit (Ici u) s - eventHit (Ici u) 0 := by
  have hi : IntervalIntegrable (eventHit (Ici u)) volume 0 v := by
    exact intervalIntegrable_iff.mpr
      (((intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := 0) (b := v)).def').indicator
        measurableSet_Ici)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, integral_hit_Ici,
    intervalIntegral.integral_const]
  simp only [checkLoss, sub_zero, zero_sub, neg_sub, smul_eq_mul]
  ring

/-- Away from ties the paper's strict score agrees with the weak base term. -/
theorem knight_identity_off_tie (τ v : ℝ) {u : ℝ} (hu : u ≠ 0) :
    checkLoss τ (u-v) - checkLoss τ u =
      -v * (τ - eventHit (Ioi u) 0) +
        ∫ s in (0:ℝ)..v, eventHit (Ici u) s - eventHit (Ici u) 0 := by
  rw [knight_identity]
  have hb : eventHit (Ici u) 0 = eventHit (Ioi u) 0 := by
    rcases lt_or_gt_of_ne hu with h | h
    · simp [eventHit, h, h.le]
    · simp [eventHit, not_le.mpr h, not_lt.mpr h.le]
  rw [hb]

end CheckLoss

section Variance

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded summand that vanishes outside a rare crossing event has
variance at most its squared bound times the probability of a crossing. -/
theorem variance_le_crossing (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) {A : Set Ω} (hA : MeasurableSet A)
    {K : ℝ} (hbound : ∀ᵐ ω ∂μ, |X ω| ≤ K ∧ (ω ∉ A → X ω = 0)) :
    variance X μ ≤ K^2 * μ.real A := by
  calc
    variance X μ ≤ ∫ ω, (X ω)^2 ∂μ := variance_le_expectation_sq hX.aestronglyMeasurable
    _ ≤ ∫ ω, A.indicator (fun _ => K^2) ω ∂μ := by
      apply integral_mono_ae hX.integrable_sq ((integrable_const _).indicator hA)
      filter_upwards [hbound] with ω hω
      by_cases h : ω ∈ A
      · simpa [h] using (sq_le_sq.mpr (hω.1.trans (le_abs_self K)))
      · simp [h, hω.2 h]
    _ = _ := by rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]

/-- For independent observations, summing the preceding bound yields the
finite-sample variance estimate in the proof of Lemma 9.6(ii). -/
theorem independent_remainder_variance_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℕ} (hT : 0 < T) {τ : ℝ} (hτ : 0 < τ) (X : Fin T → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (A : Fin T → Set Ω) (hA : ∀ i, MeasurableSet (A i)) {K p : ℝ}
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ K ∧ (ω ∉ A i → X i ω = 0))
    (hprob : ∀ i, μ.real (A i) ≤ p) :
    variance ((Real.sqrt (τ*T))⁻¹ • ∑ i, X i) μ ≤ K^2 * p / τ := by
  have hind' : Set.Pairwise (↑(Finset.univ : Finset (Fin T)))
      (fun i j => IndepFun (X i) (X j) μ) := fun _ _ _ _ hij => hind hij
  rw [variance_smul, IndepFun.variance_sum (fun i _ => hX i) hind']
  have hsum : (∑ i, variance (X i) μ) ≤ ∑ _ : Fin T, K^2 * p := by
    apply Finset.sum_le_sum
    intro i _
    exact (variance_le_crossing μ (hX i) (hA i) (hbound i)).trans
      (mul_le_mul_of_nonneg_left (hprob i) (sq_nonneg _))
  calc
    _ ≤ ((Real.sqrt (τ*T))⁻¹)^2 * ∑ _ : Fin T, K^2 * p :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by
      have hTr : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_pow, Real.sq_sqrt (mul_nonneg hτ.le (Nat.cast_nonneg T))]
      field_simp
      ring

/-- The independent-sampling conclusion of Lemma 9.6(ii) follows once the
crossing probabilities satisfy (9.69). Its bound C τ / √(τT) equals
C √(τ/T). -/
theorem independent_remainder_variance_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℕ → ℕ) (τ : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hτ : ∀ n, 0 < τ n)
    (hcount : Tendsto (fun n => τ n * (T n : ℝ)) atTop atTop)
    (X : (n : ℕ) → Fin (T n) → Ω → ℝ) (hX : ∀ n i, MemLp (X n i) 2 μ)
    (hind : ∀ n, Pairwise fun i j => IndepFun (X n i) (X n j) μ)
    (A : (n : ℕ) → Fin (T n) → Set Ω) (hA : ∀ n i, MeasurableSet (A n i))
    {K C : ℝ} (hb : ∀ n i, ∀ᵐ ω ∂μ, |X n i ω| ≤ K ∧ (ω ∉ A n i → X n i ω = 0))
    (hp : ∀ n i, μ.real (A n i) ≤ C * τ n / Real.sqrt (τ n * T n)) :
    Tendsto (fun n => variance ((Real.sqrt (τ n * T n))⁻¹ • ∑ i, X n i) μ) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => (Real.sqrt (τ n * (T n : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_inv] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hcount)
  apply squeeze_zero (fun _ => variance_nonneg _ μ) (g := fun n => (K^2*C) * (Real.sqrt (τ n * (T n : ℝ)))⁻¹)
  · intro n
    apply (independent_remainder_variance_le μ (hT n) (hτ n) (X n) (hX n) (hind n)
      (A n) (hA n) (hb n) (hp n)).trans
    apply le_of_eq
    calc
      _ = (K^2*C) * (Real.sqrt (τ n * (T n : ℝ)))⁻¹ * (τ n / τ n) := by ring
      _ = _ := by rw [div_self (hτ n).ne', mul_one]
  · simpa using hi.const_mul (K^2*C)

end Variance


section UniformExample

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A single unnormalized remainder from (9.49), with standardized residual
u and scalar design displacement z. -/
noncomputable def crossingRemainder (z u : ℝ) : ℝ :=
  max (z-u) 0 - max (-u) 0 - z * (if u ≤ 0 then 1 else 0)

theorem crossingRemainder_eq_integral (z u : ℝ) :
    crossingRemainder z u = ∫ s in (0 : ℝ)..z, eventHit (Ici u) s - eventHit (Ici u) 0 := by
  have hi : IntervalIntegrable (eventHit (Ici u)) volume 0 z :=
    intervalIntegrable_iff.mpr
      (((intervalIntegrable_const (c := (1:ℝ)) (μ := volume) (a := 0) (b := z)).def').indicator
        measurableSet_Ici)
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, integral_hit_Ici,
    intervalIntegral.integral_const]
  simp [crossingRemainder, eventHit, Set.indicator, smul_eq_mul]

theorem crossingRemainder_bound (z u : ℝ) : |crossingRemainder z u| ≤ |z| := by
  rw [abs_le]
  simp only [crossingRemainder, max_def, abs]
  split_ifs <;> constructor <;> linarith

theorem crossingRemainder_zero {z u : ℝ} (h : u ∉ Ioc (min 0 z) (max 0 z)) :
    crossingRemainder z u = 0 := by
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le, min_def, max_def] at h
  simp only [crossingRemainder, max_def]
  split_ifs at * <;> rcases h with h | h <;> linarith

private theorem measurable_crossing (z : ℝ) : Measurable (crossingRemainder z) := by
  have h : Measurable (fun u : ℝ => if u ≤ 0 then (1:ℝ) else 0) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  unfold crossingRemainder
  fun_prop

/-- An intercept-only uniform response gives an explicit example of
Lemma 9.6(ii). Here Q(τ)=τ and τ+z/a is the perturbed quantile threshold.
The uniform law bounds the probability of a crossing by |z|/a. -/
theorem uniform_remainder_variance_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℕ → ℕ) (τ : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hτ : ∀ n, 0 < τ n)
    (hcount : Tendsto (fun n => τ n * (T n : ℝ)) atTop atTop)
    {m : ℝ} (hm : 1 < m) (z : ℝ)
    (U : (n : ℕ) → Fin (T n) → Ω → ℝ) (hU : ∀ n i, Measurable (U n i))
    (hind : ∀ n, Pairwise fun i j => IndepFun (U n i) (U n j) μ)
    (hlaw : ∀ n i, μ.map (U n i) = volume.restrict (Icc (0:ℝ) 1)) :
    let a := fun n => Real.sqrt (τ n * T n) / ((m-1) * τ n)
    Tendsto (fun n => variance ((Real.sqrt (τ n * T n))⁻¹ •
      ∑ i, fun ω => crossingRemainder z (a n * (U n i ω - τ n))) μ) atTop (𝓝 0) := by
  intro a
  have ha (n) : 0 < a n := div_pos (Real.sqrt_pos.mpr (mul_pos (hτ n) (Nat.cast_pos.mpr (hT n))))
    (mul_pos (sub_pos.mpr hm) (hτ n))
  let g n := fun y : ℝ => crossingRemainder z (a n * (y - τ n))
  let B n := Ioc (τ n + min 0 z / a n) (τ n + max 0 z / a n)
  have hg n : Measurable (g n) :=
    (measurable_crossing z).comp (measurable_const.mul (measurable_id.sub_const (τ n)))
  refine independent_remainder_variance_tendsto μ T τ hT hτ hcount
    (fun n i => g n ∘ U n i) ?_ ?_ (fun n i => U n i ⁻¹' B n) ?_ (K := |z|) (C := |z| * (m-1)) ?_ ?_
  · intro n i
    apply MemLp.of_bound ((hg n).comp (hU n i)).aestronglyMeasurable |z|
    exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using crossingRemainder_bound z (a n * (U n i ω - τ n))
  · intro n i j hij
    exact (hind n hij).comp (hg n) (hg n)
  · intro n i
    exact (hU n i) measurableSet_Ioc
  · intro n i
    refine ae_of_all _ fun ω => ⟨crossingRemainder_bound _ _, ?_⟩
    intro ho
    apply crossingRemainder_zero
    intro hc
    apply ho
    change τ n + min 0 z / a n < U n i ω ∧ U n i ω ≤ τ n + max 0 z / a n
    constructor
    · have hl₀ : min 0 z < (U n i ω - τ n) * a n := by rw [mul_comm]; exact hc.1
      have hl := (div_lt_iff₀ (ha n)).2 hl₀
      linarith
    · have hr₀ : (U n i ω - τ n) * a n ≤ max 0 z := by rw [mul_comm]; exact hc.2
      have hr := (le_div_iff₀ (ha n)).2 hr₀
      linarith
  · intro n i
    rw [← map_measureReal_apply (hU n i) (measurableSet_Ioc : MeasurableSet (B n)),
      hlaw n i, measureReal_restrict_apply measurableSet_Ioc]
    calc
      _ ≤ volume.real (B n) := measureReal_mono inter_subset_left (by
        dsimp [B]; exact measure_Ioc_lt_top.ne)
      _ = |z| / a n := by
        rw [Real.volume_real_Ioc_of_le (add_le_add_left (div_le_div_of_nonneg_right min_le_max (ha n).le) (τ n))]
        rw [add_sub_add_left_eq_sub, ← sub_div, max_sub_min_eq_abs]
        simp
      _ = _ := by
        dsimp [a]
        rw [div_div_eq_mul_div, mul_assoc]

end UniformExample

end ExtremalQR.Intermediate
