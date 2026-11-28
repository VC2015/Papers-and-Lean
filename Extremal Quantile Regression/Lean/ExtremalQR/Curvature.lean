import ExtremalQR.Intermediate
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Quantile-density normalization for the quadratic criterion

Write `Q` for the reference quantile. Integrating its derivative between
`p` and `mp` expresses the fitted spacing in units of `p Q'(p)`.
Local uniform regular variation controls this integral and the quantile
derivative at the conditional probability `p/K(x)`.
-/

open Filter MeasureTheory Set
open scoped Topology Interval
namespace ExtremalQR.Curvature
open ExtremalQR.Intermediate

/-- The locally uniform form of regular variation used in (9.54). -/
def LocalUniformRV (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ ε > 0, ∀ᶠ p in 𝓝[>] (0 : ℝ),
    ∀ s ∈ Icc a b, |f (s*p) / f p - s^α| ≤ ε

/-- A convergent multiplier in the interior of the positive half-line may
replace the fixed multiplier in a locally uniform regular-variation limit. -/
theorem LocalUniformRV.moving {f : ℝ → ℝ} {α : ℝ} (rv : LocalUniformRV f α)
    {p l : ℕ → ℝ} {a : ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ)))
    (hl : Tendsto l atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => f (l n*p n)/f (p n)) atTop (𝓝 (a^α)) := by
  have hpow := (Real.continuousAt_rpow_const a α (Or.inl ha.ne')).tendsto.comp hl
  have he : Tendsto (fun n => f (l n*p n)/f (p n) - (l n)^α) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have half : a/2 < a := by linarith
    filter_upwards [hp.eventually (rv (a/2) (a+1) (by linarith) (by linarith) (ε/2) (by linarith)),
      hl.eventually_const_lt half,hl.eventually_lt_const (show a < a+1 by linarith)]
      with n hn hlo hhi
    simpa only [Real.dist_eq, sub_zero] using (hn (l n) ⟨hlo.le,hhi.le⟩).trans_lt
      (show ε/2 < ε by linarith)
  simpa [Function.comp_def] using he.add hpow

/-- Equation (9.63) follows by integrating the derivative of
`s ↦ Q(s p)/(p Q'(p))` from one to `m`. -/
theorem spacingIdentity (Q : ℝ → ℝ) {p m : ℝ} (hm : 1 ≤ m) (hp : p ≠ 0)
    (hQ : ∀ s ∈ Icc 1 m, DifferentiableAt ℝ Q (s*p))
    (hi : IntervalIntegrable (fun s => deriv Q (s*p) / deriv Q p) volume 1 m) :
    (Q (m*p)-Q p)/(p*deriv Q p) = ∫ s in (1:ℝ)..m, deriv Q (s*p) / deriv Q p := by
  have hder (s : ℝ) (hs : s ∈ [[(1:ℝ),m]]) : HasDerivAt
      (fun s => Q (s*p)/(p*deriv Q p)) (deriv Q (s*p)/deriv Q p) s := by
    rw [uIcc_of_le hm] at hs
    have h := ((hQ s hs).hasDerivAt.comp s ((hasDerivAt_id s).mul_const p)).div_const (p*deriv Q p)
    simpa [Function.comp_def, mul_div_mul_right _ _ hp, hp, mul_comm p] using h
  simpa [sub_div] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi).symm

/-- Equations (9.63)–(9.65) along any sequence of small positive levels.
Local uniform regular variation bounds the derivative ratios on the interval
of integration, giving the required integrability. -/
theorem spacingCurvature (Q : ℝ → ℝ) {m ξ : ℝ} (hm : 1 < m) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ)))
    (diff : ∀ᶠ n in atTop, ∀ s ∈ Icc 1 m, DifferentiableAt ℝ Q (s*p n))
    (rv : LocalUniformRV (deriv Q) (-ξ-1)) :
    Tendsto (fun n => (Q (m*p n)-Q (p n))/(p n*deriv Q (p n))) atTop (𝓝 (curvature m ξ)) := by
  classical
  let D := fun n s => deriv Q (s*p n) / deriv Q (p n)
  have hreg (ε : ℝ) (he : ε > 0) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc 1 m, |D n s - s^(-ξ-1)| ≤ ε :=
    hp.eventually (rv 1 m zero_lt_one hm.le ε he)
  have hc : ContinuousOn (fun s : ℝ => s^(-ξ-1)) (Icc 1 m) := by
    intro s hs
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans_le hs.1).ne')).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : ∀ᶠ n in atTop, IntervalIntegrable (D n) volume 1 m := by
    filter_upwards [hreg 1 zero_lt_one] with n hn
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le).mpr
    apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (((measurable_deriv Q).comp (measurable_id.mul_const (p n))).div_const (deriv Q (p n))).aestronglyMeasurable
      (M := 1+B)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Icc 1 m := ⟨hs.1.le,hs.2⟩
    calc
      ‖D n s‖ = |(D n s-s^(-ξ-1))+s^(-ξ-1)| := by simp
      _ ≤ |D n s-s^(-ξ-1)| + |s^(-ξ-1)| := abs_add_le _ _
      _ ≤ 1+B := add_le_add (hn s hs') (hB s hs')
  let A := fun n => if IntervalIntegrable (D n) volume 1 m then D n else (fun _ => 0)
  have ha (n : ℕ) : IntervalIntegrable (A n) volume 1 m := by
    by_cases h : IntervalIntegrable (D n) volume 1 m <;> simp [A,h]
  have hA (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc 1 m, |A n s - s^(-ξ-1)| ≤ ε := by
    filter_upwards [hi,hreg ε hε] with n hn he using by simpa [A,hn] using he
  apply (integrated_density_ratio_tendsto hm ξ A ha hA).congr'
  filter_upwards [hi,diff,(tendsto_nhdsWithin_iff.mp hp).2] with n hn hd hpn
  simpa [A,hn,D] using (spacingIdentity Q hm.le (ne_of_gt hpn) hd hn).symm

/-- The factor `1/K(x)^ξ` in (9.61)–(9.62) follows from R3(i) and the
regular variation of the reference derivative. Covariates may vary with
`n` whenever their tail-equivalence constants approach a positive limit. -/
theorem conditionalCurvature (Q : ℝ → ℝ) {m ξ : ℝ} (hm : 1 < m)
    {p K qd : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hK : Tendsto K atTop (𝓝 k))
    (diff : ∀ᶠ n in atTop, ∀ s ∈ Icc 1 m, DifferentiableAt ℝ Q (s*p n))
    (rv : LocalUniformRV (deriv Q) (-ξ-1))
    (eqv : Tendsto (fun n => qd n / (deriv Q (p n / K n) / K n)) atTop (𝓝 1)) :
    Tendsto (fun n => (Q (m*p n)-Q (p n))/(p n*qd n)) atTop
      (𝓝 (curvature m ξ / k^ξ)) := by
  have hki := hK.inv₀ hk.ne'
  have hratio := rv.moving hp hki (inv_pos.mpr hk)
  have hval : (k⁻¹)^(-ξ-1)/k = k^ξ := by
    rw [Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
    rw [show -(-ξ-1) = ξ+1 by ring, Real.rpow_add_one hk.ne', mul_div_cancel_right₀ _ hk.ne']
  have hden := eqv.mul (hratio.div hK hk.ne')
  rw [hval,one_mul] at hden
  have hkn := hK.eventually_const_lt hk
  have hdqn := eqv.eventually_const_lt zero_lt_one
  have hD := (spacingCurvature Q hm hp diff rv).div hden (Real.rpow_pos_of_pos hk _).ne'
  apply hD.congr'
  filter_upwards [hkn,hdqn,hratio.eventually_const_lt (Real.rpow_pos_of_pos (inv_pos.mpr hk) _)] with n hn hd hr
  change (Q (m*p n)-Q (p n))/(p n*deriv Q (p n)) /
    ((qd n / (deriv Q (p n / K n)/K n)) *
    ((deriv Q ((K n)⁻¹*p n)/deriv Q (p n))/K n)) = _
  rw [← div_eq_inv_mul]
  have hu : deriv Q (p n / K n) ≠ 0 := by
    intro he
    simp [he] at hd
  have hdn : deriv Q (p n) ≠ 0 := by
    intro he
    simp [he] at hr
  have hadd : qd n / (deriv Q (p n/K n)/K n) *
      ((deriv Q (p n/K n)/deriv Q (p n))/K n) = qd n/deriv Q (p n) := by
    field_simp [hn.ne',hu,hdn]
    ring
  rw [hadd, ← div_div, div_div_div_cancel_right₀ hdn, div_div]

/-- Under R3(i), the conditional density at a quantile is the reciprocal of
the reference derivative at the rescaled level, up to a factor tending to one.
At two probabilities whose ratio tends to one, local uniform regular variation
therefore gives the density stability in (9.56) and (9.58). -/
theorem densityAtNearbyLevels {dQ : ℝ → ℝ} {α : ℝ} (rv : LocalUniformRV dQ α)
    {p K l f₀ f₁ : ℕ → ℝ} {k : ℝ} (hk : 0 < k)
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hK : Tendsto K atTop (𝓝 k))
    (hl : Tendsto l atTop (𝓝 1))
    (r₀ : Tendsto (fun n => (f₀ n)⁻¹/(dQ (p n/K n)/K n)) atTop (𝓝 1))
    (r₁ : Tendsto (fun n => (f₁ n)⁻¹/(dQ (l n*p n/K n)/K n)) atTop (𝓝 1)) :
    Tendsto (fun n => f₁ n/f₀ n) atTop (𝓝 1) := by
  let A := fun n => dQ (p n/K n)/K n
  let B := fun n => dQ (l n*p n/K n)/K n
  have hp' : Tendsto (fun n => p n/K n) atTop (𝓝[>] (0:ℝ)) := by
    obtain ⟨h0,hpos⟩ := tendsto_nhdsWithin_iff.mp hp
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.div hK hk.ne',
      (hpos.and (hK.eventually_const_lt hk)).mono (fun _ h => div_pos h.1 h.2)⟩
  have hr := rv.moving hp' hl zero_lt_one
  rw [Real.one_rpow] at hr
  have hratio : Tendsto (fun n => B n/A n) atTop (𝓝 1) := by
    apply hr.congr'
    filter_upwards [hK.eventually_const_lt hk] with n hn
    simp [A,B,div_div_div_cancel_right₀ hn.ne', mul_div_assoc]
  have h := (r₁.mul hratio).div r₀ one_ne_zero
  simp only [mul_one,div_one] at h
  have hrecip : Tendsto (fun n => (f₁ n)⁻¹/(f₀ n)⁻¹) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [r₀.eventually_const_lt zero_lt_one,r₁.eventually_const_lt zero_lt_one] with n h0 h1
    have hA : A n ≠ 0 := by intro he; change 0 < _ / A n at h0; simp [he] at h0
    have hB : B n ≠ 0 := by intro he; change 0 < _ / B n at h1; simp [he] at h1
    change ((f₁ n)⁻¹/B n * (B n/A n)) / ((f₀ n)⁻¹/A n) = _
    rw [div_mul_div_cancel₀ hB,div_div_div_cancel_right₀ hA]
  simpa only [inv_inv_div_inv,inv_one] using hrecip.inv₀ one_ne_zero

/-- A small shift in the quantile value can be represented by a multiplier
of the probability tending to one. Here `R n s` is the quantile increment
at multiplier `s` in units of the reference spacing. The signed limits on
the two sides of one come from the fixed-multiplier spacing limits. -/
theorem smallShiftRepresentation {R : ℕ → ℝ → ℝ} {v : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 0))
    (hcont : ∀ᶠ n in atTop, ContinuousOn (R n) (Icc (1/2:ℝ) 2))
    (hmon : ∀ᶠ n in atTop, MonotoneOn (R n) (Icc (1/2:ℝ) 2))
    (below : ∀ s : ℝ, 1/2 ≤ s → s < 1 → ∃ b < 0, Tendsto (fun n => R n s) atTop (𝓝 b))
    (above : ∀ s : ℝ, 1 < s → s ≤ 2 → ∃ b > 0, Tendsto (fun n => R n s) atTop (𝓝 b)) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 1) ∧ ∀ᶠ n in atTop, R n (l n) = v n := by
  classical
  have lo (s : ℝ) (hs : 1/2 ≤ s) (hlt : s < 1) : ∀ᶠ n in atTop, R n s < v n := by
    obtain ⟨b,hb,hu⟩ := below s hs hlt
    exact hu.eventually_lt hv hb
  have hi (s : ℝ) (hs : 1 < s) (hle : s ≤ 2) : ∀ᶠ n in atTop, v n < R n s := by
    obtain ⟨b,hb,hu⟩ := above s hs hle
    exact hv.eventually_lt hu hb
  let good := fun n => ∃ t ∈ Icc (1/2:ℝ) 2, R n t = v n
  have hg : ∀ᶠ n in atTop, good n := by
    filter_upwards [lo (1/2) le_rfl (by norm_num),hi 2 (by norm_num) le_rfl,hcont] with n hb ht hc
    exact intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 2) hc ⟨hb.le,ht.le⟩
  let l := fun n => if h : good n then h.choose else (1:ℝ)
  have hc : ∀ᶠ n in atTop, l n ∈ Icc (1/2:ℝ) 2 ∧ R n (l n) = v n := by
    filter_upwards [hg] with n hn
    simpa [l,hn] using hn.choose_spec
  refine ⟨l,tendsto_order.mpr ⟨?_,?_⟩,hc.mono (fun _ h => h.2)⟩
  · intro b hb
    let s := max (1/2:ℝ) ((b+1)/2)
    have hs : s < 1 := max_lt (by norm_num) (by linarith)
    have hbs : b < s := lt_of_lt_of_le (by linarith : b < (b+1)/2) (le_max_right _ _)
    filter_upwards [hc,hmon,lo s (le_max_left _ _) hs] with n hn hmn hsn
    exact hbs.trans (lt_of_not_ge (fun h => (not_le_of_gt hsn)
      (hn.2 ▸ hmn hn.1 ⟨le_max_left _ _,by linarith⟩ h)))
  · intro b hb
    let s := min (2:ℝ) ((b+1)/2)
    have hs : 1 < s := lt_min (by norm_num) (by linarith)
    have hsb : s < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    filter_upwards [hc,hmon,hi s hs (min_le_left _ _)] with n hn hmn hsn
    exact (lt_of_not_ge (fun h => (not_le_of_gt hsn)
      (hn.2 ▸ hmn ⟨by linarith,min_le_left _ _⟩ hn.1 h))).trans hsb

/-- Equation (9.52) at arbitrary moving covariates. Express the quantile as
`q n s = Qₓₙ(s pₙ)` and its reference spacing as `gap n`. The signed limits
of normalized quantile increments locate the perturbed value at a multiplier
approaching one. Stability of the conditional density at those probability
multipliers then gives stability at the original outcome shift. -/
theorem shiftedDensityStability {q f : ℕ → ℝ → ℝ} {v gap : ℕ → ℝ}
    (hgap : ∀ᶠ n in atTop, 0 < gap n)
    (hv : Tendsto (fun n => v n/gap n) atTop (𝓝 0))
    (hcont : ∀ᶠ n in atTop, ContinuousOn (q n) (Icc (1/2:ℝ) 2))
    (hmon : ∀ᶠ n in atTop, MonotoneOn (q n) (Icc (1/2:ℝ) 2))
    (below : ∀ s : ℝ, 1/2 ≤ s → s < 1 →
      ∃ b < 0, Tendsto (fun n => (q n s-q n 1)/gap n) atTop (𝓝 b))
    (above : ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∃ b > 0, Tendsto (fun n => (q n s-q n 1)/gap n) atTop (𝓝 b))
    (hreg : ∀ l : ℕ → ℝ, Tendsto l atTop (𝓝 1) →
      Tendsto (fun n => f n (q n (l n))/f n (q n 1)) atTop (𝓝 1)) :
    Tendsto (fun n => f n (q n 1+v n)/f n (q n 1)) atTop (𝓝 1) := by
  have hc : ∀ᶠ n in atTop, ContinuousOn (fun s => (q n s-q n 1)/gap n) (Icc (1/2:ℝ) 2) :=
    hcont.mono fun n hn => (hn.sub continuousOn_const).div_const _
  have hm : ∀ᶠ n in atTop, MonotoneOn (fun s => (q n s-q n 1)/gap n) (Icc (1/2:ℝ) 2) := by
    filter_upwards [hmon,hgap] with n hn hg s hs t ht hst
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hn hs ht hst) _) hg.le
  obtain ⟨l,hl,he⟩ := smallShiftRepresentation hv hc hm below above
  apply (hreg l hl).congr'
  filter_upwards [he,hgap] with n hn hg
  have hx : q n (l n) - q n 1 = v n := (div_left_inj' hg.ne').mp hn
  rw [show q n (l n) = q n 1+v n by linarith]

end ExtremalQR.Curvature
