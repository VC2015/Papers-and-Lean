import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Quantile regression spacings (Theorem 6.1)

The regression and tail approximations enter as hypotheses on scalar endpoint errors and
population spacings. The lemmas below propagate these approximations through differences,
ratios, and the logarithm using convergence in measure. The final calculation evaluates the
quadratic form supplied by the joint covariance in (5.8) at the dyadic levels.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ExtremalQR.Spacings

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Convergence in probability to a constant when `P` is a probability measure. -/
abbrev Converges {E : Type*} [Dist E] (P : Measure Ω) (f : ℕ → Ω → E) (a : E) :=
  TendstoInMeasure P f atTop (fun _ => a)

theorem map_const {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : ℕ → Ω → A} {a : A} {g : A → B} (hf : Converges P f a) (hg : ContinuousAt g a) :
    Converges P (fun n w => g (f n w)) (g a) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ => zero_le _) (fun n => measure_mono ?_)
  intro w hw
  exact le_of_not_gt (fun hlt => (not_lt_of_ge hw) (h hlt))

theorem pair_const {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : ℕ → Ω → A} {g : ℕ → Ω → B} {a : A} {b : B}
    (hf : Converges P f a) (hg : Converges P g b) :
    Converges P (fun n w => (f n w, g n w)) (a,b) := by
  intro ε hε
  have h := (hf ε hε).add (hg ε hε)
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le _)
  intro n
  apply le_trans _ (measure_union_le (μ := P) {w | ε ≤ dist (f n w) a} {w | ε ≤ dist (g n w) b})
  apply measure_mono
  intro w hw
  change ε ≤ dist (f n w) a ∨ ε ≤ dist (g n w) b
  change ε ≤ dist (f n w, g n w) (a, b) at hw
  rw [Prod.dist_eq] at hw
  exact le_max_iff.mp hw

private theorem deterministic {a : ℕ → ℝ} {c : ℝ} (h : Tendsto a atTop (𝓝 c)) :
    Converges P (fun n _ => a n) c := by
  intro ε hε
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  simp [not_le.mpr hn]

/-- A real sequence of random variables is bounded in probability when each prescribed
tail probability is eventually attained by a fixed deterministic cutoff. -/
def BoundedInProb (P : Measure Ω) (z : ℕ → Ω → ℝ) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P {w | M ≤ |z n w|} ≤ η

/-- This is the step from tight normalized endpoint errors in Theorem 5.1 to the
vanishing errors needed in the spacing ratio. -/
theorem small_mul_tight {a : ℕ → ℝ} {z : ℕ → Ω → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hz : BoundedInProb P z) : Converges P (fun n w => a n * z n w) 0 := by
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  obtain ⟨M, hM, htail⟩ := hz η hη
  apply eventually_atTop.mp
  filter_upwards [htail, Metric.tendsto_nhds.mp ha (ε/M) (div_pos hε hM)] with n hn hsmall
  apply le_trans (measure_mono _) hn
  intro w hw
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_mul] at *
  by_contra! hcontra
  have hlt := (mul_le_mul_of_nonneg_left hcontra.le (abs_nonneg (a n))).trans_lt
    ((lt_div_iff₀ hM).mp hsmall)
  exact (not_lt_of_ge hw) hlt

/-- Theorem 6.1(i). If the two endpoint estimation errors vanish relative to the true
spacing, the fitted spacing estimates the true spacing with vanishing relative error. -/
theorem relative_spacing {lo hi : ℕ → ℝ} {loHat hiHat : ℕ → Ω → ℝ}
    (hgap : ∀ᶠ n in atTop, hi n - lo n ≠ 0)
    (hhi : Converges P (fun n w => (hiHat n w - hi n) / (hi n - lo n)) 0)
    (hlo : Converges P (fun n w => (loHat n w - lo n) / (hi n - lo n)) 0) :
    Converges P (fun n w => (hiHat n w - loHat n w) / (hi n - lo n)) 1 := by
  let g (z : ℝ × ℝ) := 1 + z.1 - z.2
  have h := map_const (pair_const hhi hlo) (g := g) (by dsimp [g]; fun_prop)
  simp only [g, add_zero, sub_zero] at h
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hgap] with n hn
  exact Filter.Eventually.of_forall (fun w => by field_simp [hn])

/-- At each endpoint the projected quantile error is multiplied by the normalization
of Theorem 5.1. Tightness of these normalized errors and the two deterministic scale
limits suffice for (i). -/
theorem relative_spacing_of_tight_endpoints {lo hi a b : ℕ → ℝ} {loHat hiHat : ℕ → Ω → ℝ}
    (hgap : ∀ᶠ n in atTop, hi n - lo n ≠ 0)
    (hab : ∀ᶠ n in atTop, a n ≠ 0 ∧ b n ≠ 0)
    (ha : Tendsto (fun n => (a n * (hi n-lo n))⁻¹) atTop (𝓝 0))
    (hb : Tendsto (fun n => (b n * (hi n-lo n))⁻¹) atTop (𝓝 0))
    (hhi : BoundedInProb P (fun n w => a n * (hiHat n w-hi n)))
    (hlo : BoundedInProb P (fun n w => b n * (loHat n w-lo n))) :
    Converges P (fun n w => (hiHat n w-loHat n w)/(hi n-lo n)) 1 := by
  apply relative_spacing hgap
  · apply (small_mul_tight ha hhi).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hab, hgap] with n hn hg
    exact Filter.Eventually.of_forall (fun w => by field_simp [hn.1, hg]; ring)
  · apply (small_mul_tight hb hlo).congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hab, hgap] with n hn hg
    exact Filter.Eventually.of_forall (fun w => by field_simp [hn.2, hg]; ring)

/-- Theorem 6.1(ii). The fitted ratio has the population limit, and the difference between
the fitted and population ratios converges to zero. The two relative spacing errors may be
dependent. -/
theorem ratio_consistency {A B : ℕ → ℝ} {Ah Bh : ℕ → Ω → ℝ} {r : ℝ}
    (hn : ∀ᶠ n in atTop, A n ≠ 0 ∧ B n ≠ 0)
    (ha : Converges P (fun n w => Ah n w / A n) 1)
    (hb : Converges P (fun n w => Bh n w / B n) 1)
    (hr : Tendsto (fun n => A n / B n) atTop (𝓝 r)) :
    Converges P (fun n w => Ah n w / Bh n w) r ∧
    Converges P (fun n w => Ah n w / Bh n w - A n / B n) 0 := by
  let g (z : (ℝ × ℝ) × ℝ) := z.1.1 / z.1.2 * z.2
  have h := pair_const (pair_const ha hb) (deterministic (P := P) hr)
  have hg : ContinuousAt g ((1,1),r) := by dsimp [g]; fun_prop (disch := norm_num)
  have h₁ := map_const h hg
  have h₂ := map_const h (hg.sub continuous_snd.continuousAt)
  have hid (a b c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) :
      a / c / (b / d) * (c / d) = a / b := by
    by_cases h' : b = 0
    · simp [h']
    · field_simp
      ring
  constructor
  · simp only [g, div_one, one_mul] at h₁
    apply h₁.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hn] with n hn
    exact Filter.Eventually.of_forall (fun w => hid _ _ _ _ hn.1 hn.2)
  · simp only [g, div_one, one_mul, sub_self] at h₂
    apply h₂.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hn] with n hn
    exact Filter.Eventually.of_forall (fun w => congrArg (· - A n / B n) (hid _ _ _ _ hn.1 hn.2))

/-- Subtracting anchored increments at levels `ml` and `l` gives the shifted population
spacing. The third ratio compares the base spacings at the two design points. -/
theorem population_spacing {q₁ ql qml D D' : ℕ → ℝ} {s t h : ℝ}
    (hd : ∀ᶠ n in atTop, D n ≠ 0)
    (hml : Tendsto (fun n => (qml n - q₁ n) / D n) atTop (𝓝 s))
    (hl : Tendsto (fun n => (ql n - q₁ n) / D n) atTop (𝓝 t))
    (hx : Tendsto (fun n => D n / D' n) atTop (𝓝 h)) :
    Tendsto (fun n => (qml n - ql n) / D' n) atTop (𝓝 ((s-t)*h)) := by
  apply ((hml.sub hl).mul hx).congr'
  filter_upwards [hd] with n hn
  rw [← sub_div, sub_sub_sub_cancel_right, div_mul_div_cancel₀ hn]

/-- Difference of the two limits in Lemma 9.1(vi) for a power tail. -/
theorem shifted_power (l m ξ : ℝ) (hl : 0 < l) (hm : 0 < m) (hd : m ^ (-ξ) - 1 ≠ 0) :
    ((m*l)^(-ξ)-1)/(m^(-ξ)-1) - (l^(-ξ)-1)/(m^(-ξ)-1) = l^(-ξ) := by
  rw [Real.mul_rpow hm.le hl.le]
  field_simp
  ring

/-- For a logarithmic tail the shifted population spacing has limit one. -/
theorem shifted_log (l m : ℝ) (hl : 0 < l) (hm : 1 < m) :
    Real.log (m*l) / Real.log m - Real.log l / Real.log m = 1 := by
  rw [Real.log_mul (by linarith) hl.ne']
  field_simp [(Real.log_pos hm).ne']

/-- Theorem 6.1(iii). Applying the negative log-ratio to an estimated spacing ratio recovers
the tail index. At `l = 1` the ratio is uninformative and the logarithmic scale vanishes. -/
theorem pickands_consistency (l ξ : ℝ) (hl : 0 < l) (hl₁ : l ≠ 1)
    {r : ℕ → Ω → ℝ} (hr : Converges P r (l ^ (-ξ))) :
    Converges P (fun n w => -Real.log (r n w) / Real.log l) ξ := by
  have hlog := Real.log_ne_zero_of_pos_of_ne_one hl hl₁
  have h := map_const hr
    (g := fun x : ℝ => -Real.log x / Real.log l)
    ((Real.continuousAt_log (Real.rpow_pos_of_pos hl (-ξ)).ne').neg.div_const _)
  change Converges P (fun n w => -Real.log (r n w) / Real.log l) (-Real.log (l^(-ξ))/Real.log l) at h
  rw [Real.log_rpow hl] at h
  convert h using 1
  field_simp

/-- Under Lean's total real division the printed estimator degenerates to zero at
`l = 1`, regardless of the fitted ratio. In the usual partial convention it is undefined. -/
theorem unit_level_degeneracy (ratio ξ : ℝ) (hξ : ξ ≠ 0) :
    -Real.log ratio / Real.log 1 ≠ ξ := by simpa using hξ.symm

/-- Pointwise consistency at finitely many linearly independent design points gives
operator-norm consistency for the coefficient in 6.1(iv). A finite union bound suffices
even when the estimates at those points use the same observations. -/
theorem coefficients_of_design_basis {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype J] (b : Basis J ℝ E) {β : ℕ → Ω → (E →L[ℝ] ℝ)} {c : E →L[ℝ] ℝ}
    (hb : ∀ j, Converges P (fun n w => β n w (b j)) (c (b j))) : Converges P β c := by
  classical
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := b.exists_opNorm_le (F := ℝ)
  let δ := ε/(2*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let A (j : J) (n : ℕ) := {w | δ ≤ dist (β n w (b j)) (c (b j))}
  have hsum : Tendsto (fun n => ∑ j, P (A j n)) atTop (𝓝 0) := by
    simpa using (tendsto_finset_sum Finset.univ (fun j _ => hb j δ hδ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le _)
  intro n
  apply le_trans _ (measure_iUnion_fintype_le P (fun j => A j n))
  apply measure_mono
  intro w hw
  by_contra h
  have hall : ∀ j, w ∉ A j n := by simpa using h
  have hm : ‖β n w - c‖ ≤ C * δ := hbound hδ.le (fun j => by
    simpa [A, dist_eq_norm] using (lt_of_not_ge (hall j)).le)
  have heq : C*δ = ε/2 := by dsimp [δ]; field_simp; ring
  rw [heq] at hm
  change ε ≤ dist (β n w) c at hw
  rw [dist_eq_norm] at hw
  linarith

/-- Evaluating the two normalized spacing coefficients at the *random sample mean*
gives the ratio used in 6.1(iii). Both coefficients must be expressed on the same
deterministic spacing scale. -/
theorem pickands_at_sample_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℕ → Ω → (E →L[ℝ] ℝ)} {Xbar : ℕ → Ω → E}
    {c : E →L[ℝ] ℝ} {μ : E} {l ξ : ℝ} (hl : 0 < l) (hl₁ : l ≠ 1)
    (ha : Converges P A ((l^(-ξ)) • c)) (hb : Converges P B c)
    (hx : Converges P Xbar μ) (hc : c μ = 1) :
    Converges P (fun n w => -Real.log (A n w (Xbar n w) / B n w (Xbar n w)) / Real.log l) ξ := by
  have ev : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hA := map_const (pair_const ha hx) ev.continuousAt
  have hB := map_const (pair_const hb hx) ev.continuousAt
  have hq : ContinuousAt (fun z : ℝ × ℝ => z.1/z.2) (((l^(-ξ)) • c) μ,c μ) :=
    continuous_fst.continuousAt.div continuous_snd.continuousAt (by simp [hc])
  apply pickands_consistency l ξ hl hl₁
  simpa [hc] using map_const (pair_const hA hB) hq

/-- Theorem 6.1(iv), conditional on convergence of the spacing coefficient in operator norm
and of the sample mean. The probability that *any* design point has error at least
`ε` vanishes, since the designs have a common norm bound. The condition `c μ = 1` is
the paper's normalization at the mean design. -/
theorem uniform_design_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℕ → Ω → (E →L[ℝ] ℝ)} {Xbar : ℕ → Ω → E} {c : E →L[ℝ] ℝ} {μ : E}
    (hb : Converges P β c) (hx : Converges P Xbar μ) (hc : c μ = 1)
    (K : Set E) (M : ℝ) (hm : 0 < M) (hk : ∀ x ∈ K, ‖x‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P {w | ∃ x ∈ K, ε ≤ |β n w x / β n w (Xbar n w) - c x|})
      atTop (𝓝 0) := by
  let g (p : (E →L[ℝ] ℝ) × E) := (p.1 p.2)⁻¹ • p.1
  have ev : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hn : c μ ≠ 0 := hc ▸ one_ne_zero
  have hg : ContinuousAt g (c,μ) := (ev.continuousAt.inv₀ hn).smul continuous_fst.continuousAt
  have hs := map_const (pair_const hb hx) hg
  have he : g (c,μ) = c := by simp [g, hc]
  rw [he] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hs (ε/M) (div_pos hε hm)) (fun _ => zero_le _) (fun n => measure_mono ?_)
  rintro w ⟨x, hK, hx⟩
  rw [Set.mem_setOf_eq, dist_eq_norm, div_le_iff₀ hm]
  have hbd := ((g (β n w, Xbar n w) - c).le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (hk x hK) (norm_nonneg _))
  apply le_trans hx
  simpa [g, Real.norm_eq_abs, div_eq_inv_mul] using hbd

/-- Rescaling the three projected normal errors in (5.8) by the inverse square root of
their levels gives covariance entries `1 / max(i,j)` at levels 1, 2, and 4. The gradient
of the log-spacing contrast has weights `1, -(1+t), t`, up to sign and log scale. -/
theorem dyadic_quadratic_form (t : ℝ) :
    1 + (1+t)^2/2 + t^2/4
      - 2*(1+t)/2 + 2*t/4 - 2*(1+t)*t/4 = (2+t^2)/4 := by ring

/-- The covariance calculation directly on the three dyadic levels. After dividing a
standardized quantile error by the square root of its level, (5.8) gives the kernel
`min(i,j)/(i*j)` for the two level multipliers. -/
theorem dyadic_covariance_contraction (t : ℝ) :
    let L : Fin 3 → ℝ := ![1,2,4]
    let g : Fin 3 → ℝ := ![1,-(1+t),t]
    (∑ i, ∑ j, g i * g j * (min (L i) (L j) / (L i * L j))) = (2+t^2)/4 := by
  dsimp
  simp [Fin.sum_univ_three]
  norm_num
  ring

/-- This is the directional derivative of the dyadic Pickands statistic along perturbations
of its three quantiles. Here the base spacing is one and the shifted spacing is `t`. -/
theorem pickands_direction (b₁ b₂ b₄ t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
      -Real.log ((t + s*(b₄-b₂))/(1+s*(b₂-b₁))) / Real.log 2)
      (-((b₄-b₂)/t - (b₂-b₁))/Real.log 2) 0 := by
  have h₁ := (hasDerivAt_const (0 : ℝ) t).add ((hasDerivAt_id (0 : ℝ)).mul_const (b₄-b₂))
  have h₂ := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const (b₂-b₁))
  have hd := h₁.div h₂ (by simp)
  have h := (hd.log (by simpa using ht.ne')).neg.div_const (Real.log 2)
  convert h using 1
  simp [id]
  field_simp [ht.ne']
  ring

/-- At the three dyadic levels the population spacing scales are `1, t, t²`.
These factors turn the derivative into the contrast used in the covariance calculation. -/
theorem dyadic_direction (z₁ z₂ z₄ t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
      -Real.log ((t+s*(t^2*z₄ - t*z₂))/(1+s*(t*z₂-z₁))) / Real.log 2)
      (-(z₁ - (1+t)*z₂ + t*z₄)/Real.log 2) 0 := by
  convert pickands_direction z₁ (t*z₂) (t^2*z₄) t ht using 1
  field_simp [ht.ne']
  ring

/-- The centered, scaled Pickands statistic when the true lower spacing is normalized to
one and the limiting upper spacing is `t`. Any remaining upper-spacing bias is included
in `u` on the same first-order scale as its sampling error. -/
noncomputable def fluctuation (t s u v : ℝ) : ℝ :=
  -(Real.log ((t+s*u)/(1+s*v)) - Real.log t)/(s*Real.log 2)

/-- The dyadic delta method along a convergent realization of the two normalized spacing
errors. Their limiting directions can vary across realizations and may vanish. -/
theorem fluctuation_limit {t u v : ℝ} (ht : 0 < t) {s U V : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ᶠ n in atTop, s n ≠ 0)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => fluctuation t (s n) (U n) (V n)) atTop
      (𝓝 (-(u/t - v)/Real.log 2)) := by
  let R (n : ℕ) := (t+s n*U n)/(1+s n*V n)
  have hnum : Tendsto (fun n => t+s n*U n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add (hs.mul hu)
  have hden : Tendsto (fun n => 1+s n*V n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hs.mul hv)
  have hr : Tendsto R atTop (𝓝 t) := by simpa [R] using hnum.div hden one_ne_zero
  have hnorm : Tendsto (fun n => (R n-t)/s n) atTop (𝓝 (u-t*v)) := by
    have hh := (hu.sub ((tendsto_const_nhds (x := t)).mul hv)).div hden one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hs', hden.eventually_ne one_ne_zero] with n hn hdn
    dsimp [R] at *
    field_simp [hn, hdn]
    ring
  have hder := Real.hasDerivAt_log ht.ne'
  have hds : Tendsto (fun n => dslope Real.log t (R n)) atTop (𝓝 t⁻¹) := by
    simpa [hder.deriv] using
      ((continuousAt_dslope_same.mpr hder.differentiableAt).tendsto.comp hr)
  have h := (hnorm.mul hds).neg.div_const (Real.log 2)
  convert h using 1
  · funext n
    have hlog := sub_smul_dslope Real.log t (R n)
    change (R n - t)*dslope Real.log t (R n) = _ at hlog
    change -(Real.log (R n) - Real.log t) / (s n * Real.log 2) = _
    rw [← hlog]
    ring
  · field_simp [ht.ne']

/-- On a coupling where the normalized spacing errors converge jointly almost surely,
the Pickands fluctuation converges in the bounded-continuous-test formulation of weak
convergence. The joint Gaussian coupling and its covariance are separate inputs. -/
theorem fluctuation_weak_of_coupling [IsFiniteMeasure P] {t : ℝ} (ht : 0 < t)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ᶠ n in atTop, s n ≠ 0)
    {U V : ℕ → Ω → ℝ} {u v : Ω → ℝ} (um : ∀ n, Measurable (U n)) (vm : ∀ n, Measurable (V n))
    (hu : ∀ᵐ w ∂P, Tendsto (fun n => U n w) atTop (𝓝 (u w)))
    (hv : ∀ᵐ w ∂P, Tendsto (fun n => V n w) atTop (𝓝 (v w)))
    (f : ℝ → ℝ) (hcont : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun n => ∫ w, f (fluctuation t (s n) (U n w) (V n w)) ∂P)
      atTop (𝓝 (∫ w, f (-(u w/t - v w)/Real.log 2) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    apply (hcont.measurable.comp _).aestronglyMeasurable
    dsimp [fluctuation]
    measurability
  · exact integrable_const C
  · exact fun _ => Filter.Eventually.of_forall (fun _ => hC _)
  · filter_upwards [hu, hv] with w huw hvw
    exact hcont.continuousAt.tendsto.comp (fluctuation_limit ht hs hs' huw hvw)

/-- Regression Pickands estimate from the three fitted scalar quantiles at the sample
mean. The indices 0, 1, and 2 denote levels τ, 2τ, and 4τ. -/
noncomputable def rawPickands (q : Fin 3 → ℝ) : ℝ :=
  -Real.log ((q 2-q 1)/(q 1-q 0)) / Real.log 2

/-- A pathwise form of the delta method starting from the three *quantiles*. Here `d j n`
is the true mean-design spacing at level j and `s` is the reciprocal of √(τT).
Dividing the projected statistic in (5.3) by the square root of its level multiplier gives
the normalization in `hz`. Both the shared middle quantile and the population bias enter
the calculation. -/
theorem raw_pickands_limit {t : ℝ} (ht : 0 < t) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ᶠ n in atTop, s n ≠ 0)
    {q qh d : Fin 3 → ℕ → ℝ} {z : Fin 3 → ℝ}
    (hD : ∀ᶠ n in atTop, q 1 n-q 0 n ≠ 0)
    (hr : ∀ j : Fin 3, Tendsto (fun n => d j n/(q 1 n-q 0 n)) atTop
      (𝓝 ((![1,t,t^2] : Fin 3 → ℝ) j)))
    (hb : Tendsto (fun n => ((q 2 n-q 1 n)/(q 1 n-q 0 n)-t)/s n) atTop (𝓝 0))
    (hz : ∀ j, Tendsto (fun n => (qh j n-q j n)/(s n*d j n)) atTop (𝓝 (z j))) :
    Tendsto (fun n => (rawPickands (fun j => qh j n) + Real.log t/Real.log 2)/s n)
      atTop (𝓝 (-(z 0-(1+t)*z 1+t*z 2)/Real.log 2)) := by
  let D := fun n => q 1 n-q 0 n
  let e := fun j n => (qh j n-q j n)/(s n*D n)
  let b := fun n => ((q 2 n-q 1 n)/D n-t)/s n
  let r : Fin 3 → ℝ := ![1,t,t^2]
  have he (j : Fin 3) : Tendsto (e j) atTop (𝓝 (z j*r j)) := by
    have hp : r j ≠ 0 := by fin_cases j <;> simp [r, ht.ne']
    apply ((hz j).mul (hr j)).congr'
    filter_upwards [hs', hD, (hr j).eventually_ne hp] with n hsn hd hdn
    have hdj : d j n ≠ 0 := by intro h; exact hdn (by simp [h])
    dsimp [e, D] at *
    field_simp [hsn, hd, hdj]
    ring
  have hV := (he 1).sub (he 0)
  have hU := ((he 2).sub (he 1)).add hb
  change Tendsto (fun n => e 2 n-e 1 n+b n) atTop _ at hU
  have hfl := fluctuation_limit ht hs hs' hU hV
  have hl : -( (z 2*r 2-z 1*r 1+0)/t - (z 1*r 1-z 0*r 0))/Real.log 2 =
      -(z 0-(1+t)*z 1+t*z 2)/Real.log 2 := by
    dsimp [r]
    field_simp [ht.ne']
    ring
  rw [hl] at hfl
  apply hfl.congr'
  filter_upwards [hs', hD] with n hsn hd
  have hu : t+s n*(e 2 n-e 1 n+b n) = (qh 2 n-qh 1 n)/D n := by
    dsimp [e, b, D]
    field_simp [hsn, hd]
    ring
  have hv : 1+s n*(e 1 n-e 0 n) = (qh 1 n-qh 0 n)/D n := by
    dsimp [e, D]
    field_simp [hsn, hd]
    ring
  dsimp only [fluctuation, rawPickands]
  rw [hu, hv, div_div_div_cancel_right₀ hd]
  ring

/-- Projection of the coupled vector limit (5.3) at the sample mean. Here `k` is the
level multiplier (1, 2, or 4), `D` is its mean-design population spacing, and
`s=1/√(τT)`. This supplies each scalar normalized quantile limit used above. -/
theorem project_quantile_at_sample_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℕ → (E →L[ℝ] ℝ)} {βhat : ℕ → Ω → (E →L[ℝ] ℝ)} {Xbar : ℕ → Ω → E}
    {s D : ℕ → ℝ} {k : ℝ} (hk : 0 < k) {μ : E} {z : Ω → (E →L[ℝ] ℝ)}
    (hx : ∀ᵐ w ∂P, Tendsto (fun n => Xbar n w) atTop (𝓝 μ))
    (hz : ∀ᵐ w ∂P, Tendsto (fun n => (Real.sqrt k/(s n*D n)) • (βhat n w-β n))
      atTop (𝓝 (z w))) :
    ∀ᵐ w ∂P, Tendsto (fun n => ((βhat n w) (Xbar n w)-β n (Xbar n w))/(s n*D n))
      atTop (𝓝 ((z w μ)/Real.sqrt k)) := by
  have ev : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  filter_upwards [hx, hz] with w hxw hzw
  apply ((ev.continuousAt.tendsto.comp (hzw.prodMk_nhds hxw)).div_const (Real.sqrt k)).congr'
  filter_upwards with n
  dsimp [Function.comp_def]
  by_cases hn : s n*D n = 0
  · simp [hn]
  · field_simp [hn, (Real.sqrt_pos.mpr hk).ne']
    ring

/-- If the projected three-level statistics in Theorem 5.1 have an almost surely
convergent joint representation, these *actual fitted quantiles* satisfy the bounded-test
weak limit in 6.1(v). The test integral is invariant under replacing the fitted quantiles
and their limiting contrast by equal-law copies. -/
theorem raw_pickands_weak_of_coupling [IsFiniteMeasure P] {ξ : ℝ}
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ᶠ n in atTop, s n ≠ 0)
    {q qh : Fin 3 → ℕ → Ω → ℝ} {d : Fin 3 → ℕ → ℝ} {z : Fin 3 → Ω → ℝ}
    (hm : ∀ j n, Measurable (qh j n))
    (hD : ∀ᵐ w ∂P, ∀ᶠ n in atTop, q 1 n w-q 0 n w ≠ 0)
    (hr : ∀ᵐ w ∂P, ∀ j : Fin 3, Tendsto (fun n => d j n/(q 1 n w-q 0 n w)) atTop
      (𝓝 ((![1,(2:ℝ)^(-ξ),((2:ℝ)^(-ξ))^2] : Fin 3 → ℝ) j)))
    (hb : ∀ᵐ w ∂P, Tendsto (fun n =>
      ((q 2 n w-q 1 n w)/(q 1 n w-q 0 n w)-(2:ℝ)^(-ξ))/s n) atTop (𝓝 0))
    (hz : ∀ᵐ w ∂P, ∀ j, Tendsto (fun n => (qh j n w-q j n w)/(s n*d j n)) atTop (𝓝 (z j w)))
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun n => ∫ w, f ((rawPickands (fun j => qh j n w)-ξ)/s n) ∂P)
      atTop (𝓝 (∫ w, f (-(z 0 w-(1+(2:ℝ)^(-ξ))*z 1 w+(2:ℝ)^(-ξ)*z 2 w)/Real.log 2) ∂P)) := by
  have hl : Real.log ((2:ℝ)^(-ξ))/Real.log 2 = -ξ := by
    rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    apply (hf.measurable.comp _).aestronglyMeasurable
    dsimp [rawPickands]
    measurability
  · exact integrable_const C
  · exact fun _ => Filter.Eventually.of_forall (fun _ => hC _)
  · filter_upwards [hD, hr, hb, hz] with w hd hrw hbw hzw
    apply hf.continuousAt.tendsto.comp
    have h := raw_pickands_limit (q := fun j n => q j n w) (qh := fun j n => qh j n w)
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (-ξ)) hs hs' hd hrw hbw hzw
    simpa [hl, sub_eq_add_neg] using h

/-- The one-dimensional projections of the centered Gaussian vector in (5.8), after
dividing each component by the square root of its dyadic level. The scalar `v` is the
variance of the projected statistic at the first level, namely μ'Ω₀μ. -/
def JointDyadicGaussian (P : Measure Ω) (z : Fin 3 → Ω → ℝ) (v : NNReal) : Prop :=
  ∀ a : Fin 3 → ℝ, P.map (fun w => ∑ j, a j*z j w) =
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((v:ℝ) *
      ∑ i, ∑ j, a i * a j * (min ((![1,2,4] : Fin 3 → ℝ) i) ((![1,2,4] : Fin 3 → ℝ) j) /
        ((![1,2,4] : Fin 3 → ℝ) i * (![1,2,4] : Fin 3 → ℝ) j))))

/-- Under the joint Gaussian limit in 5.1, the projected limit contrast for the fitted
dyadic statistic has precisely the variance computed in (6.2). -/
theorem gaussian_contrast {z : Fin 3 → Ω → ℝ} {v : NNReal} (hg : JointDyadicGaussian P z v)
    (t : ℝ) :
    P.map (fun w => -(z 0 w-(1+t)*z 1 w+t*z 2 w)/Real.log 2) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal ((v:ℝ)*(2+t^2)/(4*(Real.log 2)^2))) := by
  let g : Fin 3 → ℝ := ![-1/Real.log 2,(1+t)/Real.log 2,-t/Real.log 2]
  have he (w : Ω) : ∑ j, g j*z j w = -(z 0 w-(1+t)*z 1 w+t*z 2 w)/Real.log 2 := by
    simp [g, Fin.sum_univ_three]
    ring
  have h := hg g
  simp_rw [he] at h
  rw [h]
  congr 2
  simp [g, Fin.sum_univ_three]
  norm_num
  ring

/-- Theorem 6.1(v) from the joint Gaussian representation in Theorem 5.1, the
population spacing limits, and the negligible centering bias. The conclusion concerns
the raw regression Pickands statistic and a univariate Gaussian measure. -/
theorem raw_pickands_gaussian [IsFiniteMeasure P] {ξ : ℝ}
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs' : ∀ᶠ n in atTop, s n ≠ 0)
    {q qh : Fin 3 → ℕ → Ω → ℝ} {d : Fin 3 → ℕ → ℝ} {z : Fin 3 → Ω → ℝ}
    (hm : ∀ j n, Measurable (qh j n))
    (hD : ∀ᵐ w ∂P, ∀ᶠ n in atTop, q 1 n w-q 0 n w ≠ 0)
    (hr : ∀ᵐ w ∂P, ∀ j : Fin 3, Tendsto (fun n => d j n/(q 1 n w-q 0 n w)) atTop
      (𝓝 ((![1,(2:ℝ)^(-ξ),((2:ℝ)^(-ξ))^2] : Fin 3 → ℝ) j)))
    (hb : ∀ᵐ w ∂P, Tendsto (fun n =>
      ((q 2 n w-q 1 n w)/(q 1 n w-q 0 n w)-(2:ℝ)^(-ξ))/s n) atTop (𝓝 0))
    (hz : ∀ᵐ w ∂P, ∀ j, Tendsto (fun n => (qh j n w-q j n w)/(s n*d j n)) atTop (𝓝 (z j w)))
    {v : NNReal} (hg : JointDyadicGaussian P z v) (zm : ∀ j, Measurable (z j))
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Tendsto (fun n => ∫ w, f ((rawPickands (fun j => qh j n w)-ξ)/s n) ∂P)
      atTop (𝓝 (∫ y, f y ∂ProbabilityTheory.gaussianReal 0
        (Real.toNNReal ((v:ℝ)*(2+((2:ℝ)^(-ξ))^2)/(4*(Real.log 2)^2))))) := by
  have hmz : Measurable (fun w => -(z 0 w - (1+(2:ℝ)^(-ξ))*z 1 w + (2:ℝ)^(-ξ)*z 2 w)/Real.log 2) := by fun_prop
  rw [← gaussian_contrast hg ((2:ℝ)^(-ξ)), integral_map hmz.aemeasurable hf.aestronglyMeasurable]
  exact raw_pickands_weak_of_coupling hs hs' hm hD hr hb hz f hf C hC

/-- Rewriting the dyadic variance with `a = 2^ξ` yields (6.2) when `ξ ≠ 0`; the model's
projected design variance is `π`. -/
theorem pickands_variance (a ξ π c : ℝ) (ha : a ≠ 0) (hone : a ≠ 1) (hc : c ≠ 0) :
    π * (ξ/(a⁻¹-1))^2 * ((2+(a⁻¹)^2)/4) / c^2 =
      π * (ξ^2 * (2*a^2+1)) / (2*(a-1)*c)^2 := by
  have hid : a⁻¹ - 1 = -(a-1)/a := by field_simp
  rw [hid, div_div_eq_mul_div]
  generalize h : a - 1 = b at *
  have hb : b ≠ 0 := by rw [← h]; exact sub_ne_zero.mpr hone
  simp only [div_pow, mul_pow, neg_sq, inv_pow]
  field_simp [ha, hb, hc]
  ring

/-- Substituting (5.4) into the limiting variance of `raw_pickands_gaussian` gives
(6.2). At ξ = 0 the normalization in (5.4) is logarithmic. -/
theorem variance_from_intermediate (ξ π : ℝ) :
    (if ξ = 0 then π/(Real.log 2)^2 else π*(ξ/((2:ℝ)^(-ξ)-1))^2) *
        (2+((2:ℝ)^(-ξ))^2)/(4*(Real.log 2)^2) =
      if ξ = 0 then 3*π/(4*(Real.log 2)^4)
      else π*(ξ^2*(2^((2:ℝ)*ξ+1)+1))/(2*((2:ℝ)^ξ-1)*Real.log 2)^2 := by
  have hp : 0 < (2:ℝ) := by norm_num
  have hc : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  by_cases hξ : ξ = 0
  · simp [hξ]
    ring
  · simp only [if_neg hξ]
    have hn : (2:ℝ)^ξ ≠ 1 := by
      intro h
      apply hξ
      exact (Real.rpow_right_inj hp (by norm_num)).mp (by simpa using h)
    have hpow : (2:ℝ)^((2:ℝ)*ξ+1) = 2*((2:ℝ)^ξ)^2 := by
      rw [Real.rpow_add hp, mul_comm (2:ℝ) ξ, Real.rpow_mul hp.le]
      norm_num
      ring
    rw [hpow, Real.rpow_neg hp.le]
    convert pickands_variance ((2:ℝ)^ξ) ξ π (Real.log 2) (Real.rpow_pos_of_pos hp ξ).ne' hn hc using 1
    ring

/-- The variance in (6.2) has a removable singularity at a zero tail index. -/
theorem variance_at_zero (π : ℝ) :
    Tendsto (fun ξ : ℝ =>
      π * (ξ ^ 2 * (2 * ((2 : ℝ) ^ ξ)^2 + 1)) /
        (2 * ((2 : ℝ)^ξ - 1) * Real.log 2)^2)
      (𝓝[≠] 0) (𝓝 (3*π/(4*(Real.log 2)^4))) := by
  have hc : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hder := (Real.hasStrictDerivAt_const_rpow (a := (2 : ℝ)) (by norm_num) 0).hasDerivAt
  have hs : Tendsto (fun ξ : ℝ => ξ / ((2 : ℝ)^ξ - 1)) (𝓝[≠] 0) (𝓝 (Real.log 2)⁻¹) := by
    have hlim : Tendsto (fun ξ : ℝ => ξ⁻¹ * ((2 : ℝ)^ξ - 1)) (𝓝[≠] 0) (𝓝 (Real.log 2)) := by
      simpa [smul_eq_mul] using hder.tendsto_slope_zero
    simpa [div_eq_mul_inv, mul_comm] using hlim.inv₀ hc
  have hp : Tendsto (fun ξ : ℝ => (2 : ℝ)^ξ) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_const_nhds (x := π)).mul (hs.pow 2)).mul
    (((tendsto_const_nhds (x := (2 : ℝ))).mul (hp.pow 2)).add (tendsto_const_nhds (x := (1 : ℝ))))
  have hf := h.div_const ((2 * Real.log 2)^2)
  convert hf using 1
  · funext ξ
    simp [div_eq_mul_inv, mul_pow]
    ring
  · field_simp
    ring

/-- Remark 6.1. With an intercept equal to one, the corresponding column of the
second-moment matrix is the mean vector. Hence the homogeneous-design multiplier is one. -/
theorem homogeneous_design_factor {J : Type*} [Fintype J] [DecidableEq J] [IsProbabilityMeasure P]
    (j₀ : J) (X : Ω → J → ℝ) (h₀ : ∀ᵐ w ∂P, X w j₀ = 1)
    (Q : Matrix J J ℝ) (hQ : ∀ i j, Q i j = ∫ w, X w i * X w j ∂P) (hdet : IsUnit Q.det)
    (μ : J → ℝ) (hμ : ∀ i, μ i = ∫ w, X w i ∂P) :
    dotProduct μ (Q⁻¹.mulVec μ) = 1 := by
  have hcol : Q.mulVec (Pi.single j₀ 1) = μ := by
    rw [Matrix.mulVec_single_one]
    funext i
    change Q i j₀ = μ i
    rw [hQ, hμ]
    apply integral_congr_ae
    filter_upwards [h₀] with w hw
    simp [hw]
  have hinv : Q⁻¹.mulVec μ = Pi.single j₀ 1 := by
    rw [← hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mulVec]
  rw [hinv, dotProduct_single_one, hμ]
  calc
    (∫ w, X w j₀ ∂P) = ∫ _ : Ω, (1 : ℝ) ∂P := integral_congr_ae h₀
    _ = 1 := by simp


/-- The feasible scaling in (5.9) evaluates the fitted spacing at the sample mean.
On a basis we combine the population spacing limit with the two tight endpoint
errors. Continuity then allows the covariate mean to vary with the sample. -/
theorem feasible_scale_ratio {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    (b : Basis J ℝ E) (hi lo : ℕ → E →L[ℝ] ℝ)
    (hiHat loHat : ℕ → Ω → E →L[ℝ] ℝ) (Xbar : ℕ → Ω → E) (μ : E) (c : E →L[ℝ] ℝ)
    (d aHi aLo size : ℕ → ℝ) (hμ : c μ = 1)
    (hd : ∀ n, d n = (hi n - lo n) μ)
    (hn : ∀ᶠ n in atTop, aHi n ≠ 0 ∧ aLo n ≠ 0 ∧ d n ≠ 0 ∧ size n ≠ 0)
    (hh : Tendsto (fun n => (aHi n * d n)⁻¹) atTop (𝓝 0))
    (hl : Tendsto (fun n => (aLo n * d n)⁻¹) atTop (𝓝 0))
    (th : ∀ j, BoundedInProb P (fun n ω => aHi n * ((hiHat n ω - hi n) (b j))))
    (tl : ∀ j, BoundedInProb P (fun n ω => aLo n * ((loHat n ω - lo n) (b j))))
    (pop : ∀ j, Tendsto (fun n => (hi n - lo n) (b j) / d n) atTop (𝓝 (c (b j))))
    (hx : Converges P Xbar μ) :
    Converges P (fun n ω => (size n / (hi n - lo n) μ) /
      (size n / (hiHat n ω - loHat n ω) (Xbar n ω))) 1 ∧
    Tendsto (fun n => P {ω | (hiHat n ω - loHat n ω) (Xbar n ω) = 0}) atTop (𝓝 0) := by
  let B := fun n ω => (d n)⁻¹ • (hiHat n ω - loHat n ω)
  have hb : Converges P B c := by
    apply coefficients_of_design_basis b
    intro j
    let f (z : (ℝ × ℝ) × ℝ) := z.1.1 - z.1.2 + z.2
    have h := map_const (pair_const (pair_const (small_mul_tight hh (th j))
      (small_mul_tight hl (tl j))) (deterministic (P := P) (pop j)))
      (g := f) (by dsimp [f]; fun_prop)
    have heq : ∀ᶠ n in atTop, (fun ω => f (((aHi n * d n)⁻¹ * (aHi n *
        (hiHat n ω - hi n) (b j)), (aLo n * d n)⁻¹ * (aLo n * (loHat n ω - lo n) (b j))),
        (hi n - lo n) (b j) / d n)) = (fun ω => B n ω (b j)) := by
      filter_upwards [hn] with n hn'
      funext ω
      simp only [B, f, ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sub_apply]
      field_simp [hn'.1, hn'.2.1, hn'.2.2.1]
      ring
    apply h.congr' (heq.mono fun _ h => Filter.EventuallyEq.of_eq h) _
    simp [f]
  have ev : Continuous (fun y : (E →L[ℝ] ℝ) × E => y.1 y.2) := continuous_fst.clm_apply continuous_snd
  have hval : Converges P (fun n ω => B n ω (Xbar n ω)) 1 := by
    simpa [hμ] using map_const (pair_const hb hx) ev.continuousAt
  constructor
  · apply hval.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [hn] with n h
    apply Filter.Eventually.of_forall
    intro ω
    simp only [B, ContinuousLinearMap.smul_apply, smul_eq_mul, ← hd n, div_div_eq_mul_div]
    field_simp [h.2.2.2, h.2.2.1]
    ring
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hval 1 zero_lt_one) (fun _ => zero_le _)
    intro n
    apply measure_mono
    intro ω h
    change (hiHat n ω - loHat n ω) (Xbar n ω) = 0 at h
    change 1 ≤ dist (B n ω (Xbar n ω)) 1
    simp only [B, ContinuousLinearMap.smul_apply, smul_eq_mul, h, mul_zero]
    norm_num [Real.dist_eq]

end ExtremalQR.Spacings
