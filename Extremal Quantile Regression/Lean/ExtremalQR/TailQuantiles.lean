import ExtremalQR.Classification

/-! # Inversion at arbitrary tail probabilities

Theorem 3.1 can use probabilities of the form `F(z)`. The appendix requires
quantiles at all sufficiently small probabilities, including probabilities
inside jumps of the CDF. The first result brackets the probability at a
quantile between nearby CDF values and shows that the relative discrepancy
vanishes. The second result uses these quantiles as the centers of the
conditional inversion, allowing the multiplier of the tail probability to vary.
-/

open Filter Set
open scoped Topology

namespace ExtremalQR.TailQuantiles

open ExtremalQR.Inversion

variable {I : Type*} {L : Filter I}

/-- If the baseline CDF has the extreme-value tail limits on a family of
thresholds on either side of its quantile, then its value at that quantile is
asymptotic to the target probability. This is the generalized-inverse assertion
in Lemma 9.2(i). No continuity of the CDF at the quantile is required. -/
theorem cdfAtQuantile {F : ℝ → ℝ} {q p : I → ℝ} {y : I → ℝ → ℝ}
    (hFq : ∀ᶠ i in L, 0 < F (q i)) (hq : ∀ᶠ i in L, QuantileCut F (p i) (q i))
    (below : ∀ s < 0, ∀ᶠ i in L, y i s < q i)
    (above : ∀ s > 0, ∀ᶠ i in L, q i < y i s)
    (hF : ∀ s, Tendsto (fun i => F (y i s) / F (q i)) L (𝓝 (Real.exp s))) :
    Tendsto (fun i => F (q i) / p i) L (𝓝 1) := by
  have h : Tendsto (fun i => p i / F (q i)) L (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      have he : Tendsto Real.exp (𝓝[<] (0 : ℝ)) (𝓝 1) := by
        simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
      obtain ⟨s, hbs, hs⟩ := ((he.eventually_const_lt hb).and
        (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
      filter_upwards [(hF s).eventually_const_lt hbs, below s hs, hq, hFq] with i hi hsi hqi hpos
      exact hi.trans_le ((div_le_div_iff_of_pos_right hpos).mpr (hqi.below _ hsi))
    · intro b hb
      have he : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using (Real.continuous_exp.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      obtain ⟨s, hsb, hs⟩ := ((he.eventually_lt_const hb).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      filter_upwards [(hF s).eventually_lt_const hsb, above s hs, hq, hFq] with i hi hsi hqi hpos
      exact ((div_lt_div_iff_of_pos_right hpos).mpr (hqi.above _ hsi)).trans hi
  simpa using h.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

/-- Let `q` be the baseline quantile at the level `p`, and `u` the
conditional quantile at the level `mᵢ p`, where `mᵢ → m > 0`. The test
threshold indexed by `s` has baseline probability asymptotic to
`F(q) exp(s)`. If the conditional-to-baseline CDF ratio there tends to
`K`, the conditional quantile is obtained at the limiting test index
`log m - log K`. -/
theorem quantileAtMultiple {F G : ℝ → ℝ} {p q u multiplier center scale : I → ℝ}
    {m K : ℝ} {shape : ℝ → ℝ}
    (hm : 0 < m) (hK : 0 < K) (hM : Tendsto multiplier L (𝓝 m))
    (hp : ∀ᶠ i in L, 0 < p i) (hFq : ∀ᶠ i in L, 0 < F (q i))
    (hscale : ∀ᶠ i in L, 0 < scale i)
    (hs : StrictMono shape) (hc : Continuous shape)
    (hbase : ∀ᶠ i in L, center i + scale i * shape 0 = q i)
    (hq : ∀ᶠ i in L, QuantileCut F (p i) (q i))
    (hu : ∀ᶠ i in L, QuantileCut G (multiplier i * p i) (u i))
    (hF : ∀ s, Tendsto (fun i => F (center i + scale i * shape s) / F (q i))
      L (𝓝 (Real.exp s)))
    (hG : ∀ s, Tendsto (fun i => G (center i + scale i * shape s) /
      F (center i + scale i * shape s)) L (𝓝 K)) :
    Tendsto (fun i => (u i - center i) / scale i) L (𝓝 (shape (Real.log m - Real.log K))) := by
  have below (s : ℝ) (hs' : s < 0) : ∀ᶠ i in L, center i + scale i * shape s < q i := by
    filter_upwards [hscale, hbase] with i hsi hbi
    rw [← hbi]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hs hs') hsi) _
  have above (s : ℝ) (hs' : 0 < s) : ∀ᶠ i in L, q i < center i + scale i * shape s := by
    filter_upwards [hscale, hbase] with i hsi hbi
    rw [← hbi]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hs hs') hsi) _
  have hlevel := cdfAtQuantile hFq hq below above hF
  have hmpos := hM.eventually_const_lt hm
  have htarget : ∀ᶠ i in L, 0 < multiplier i * p i :=
    (hmpos.and hp).mono (fun i hi => mul_pos hi.1 hi.2)
  have ht (s : ℝ) : Tendsto (fun i => G (center i + scale i * shape s) / (multiplier i * p i))
      L (𝓝 ((K/m) * Real.exp s)) := by
    have htest := conditionalRatio (Real.exp_pos s) (hG s) (hF s)
    have h := (htest.mul hlevel).div hM hm.ne'
    have he : K * Real.exp s * 1 / m = K / m * Real.exp s := by ring
    rw [he] at h
    apply h.congr'
    filter_upwards [hFq, hp, hmpos] with i hqi hpi hmi
    dsimp
    field_simp [hqi.ne', hpi.ne', hmi.ne']
    exact Or.inl (mul_comm _ _)
  have h := invertConditional (div_pos hK hm) hc htarget hscale hu ht
  rwa [Real.log_div hK.ne' hm.ne', neg_sub] at h

/-- In the Gumbel domain the test thresholds are additive. The conditional
quantile at level `multiplier * p` differs from the reference quantile at `p`
by `log m - log K` auxiliary units. -/
theorem gumbelAtMultiple {F G : ℝ → ℝ} {p q u multiplier a : I → ℝ} {m K : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hM : Tendsto multiplier L (𝓝 m))
    (hp : ∀ᶠ i in L, 0 < p i) (hFq : ∀ᶠ i in L, 0 < F (q i))
    (ha : ∀ᶠ i in L, 0 < a i)
    (hq : ∀ᶠ i in L, QuantileCut F (p i) (q i))
    (hu : ∀ᶠ i in L, QuantileCut G (multiplier i * p i) (u i))
    (hF : ∀ s, Tendsto (fun i => F (q i + a i * s) / F (q i)) L (𝓝 (Real.exp s)))
    (hG : ∀ s, Tendsto (fun i => G (q i + a i * s) / F (q i + a i * s)) L (𝓝 K)) :
    Tendsto (fun i => (u i - q i) / a i) L (𝓝 (Real.log m - Real.log K)) :=
  quantileAtMultiple (shape := id) hm hK hM hp hFq ha strictMono_id continuous_id
    (Eventually.of_forall (fun i => by simp)) hq hu hF hG

/-- For both power domains, the conditional quantile divided by the baseline
quantile converges to `(K/m)^ξ`. The sign of the reference quantile is
chosen according to the endpoint, so `d*q` is positive in either case. -/
theorem powerAtMultiple {F G : ℝ → ℝ} {p q u multiplier : I → ℝ} {m K ξ d : ℝ}
    (hm : 0 < m) (hK : 0 < K) (hM : Tendsto multiplier L (𝓝 m))
    (types : (d = 1 ∧ ξ < 0) ∨ (d = -1 ∧ 0 < ξ))
    (hp : ∀ᶠ i in L, 0 < p i) (hFq : ∀ᶠ i in L, 0 < F (q i))
    (hsign : ∀ᶠ i in L, 0 < d * q i)
    (hq : ∀ᶠ i in L, QuantileCut F (p i) (q i))
    (hu : ∀ᶠ i in L, QuantileCut G (multiplier i * p i) (u i))
    (hF : ∀ v : ℝ, 0 < v → Tendsto (fun i => F (v * q i) / F (q i)) L (𝓝 (v ^ (-1/ξ))))
    (hG : ∀ v : ℝ, 0 < v → Tendsto (fun i => G (v * q i) / F (v * q i)) L (𝓝 K)) :
    Tendsto (fun i => u i / q i) L (𝓝 ((K / m) ^ ξ)) := by
  let shape := fun s : ℝ => d * Real.exp (-ξ * s)
  have hd : d*d=1 := by rcases types with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  have hξ : ξ ≠ 0 := by rcases types with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
  have hc : Continuous shape := by dsimp [shape]; fun_prop
  have hs : StrictMono shape := by
    intro s t hst
    dsimp [shape]
    rcases types with ⟨rfl,hξ'⟩ | ⟨rfl,hξ'⟩
    · simpa using Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst (neg_pos.mpr hξ'))
    · simp only [neg_one_mul, neg_lt_neg_iff, Real.exp_lt_exp]
      exact mul_lt_mul_of_neg_left hst (neg_neg_of_pos hξ')
  have y (i : I) (s : ℝ) : 0 + d * q i * shape s = Real.exp (-ξ*s) * q i := by
    dsimp [shape]
    linear_combination (q i * Real.exp (-ξ*s)) * hd
  have hb : ∀ᶠ i in L, 0 + d * q i * shape 0 = q i :=
    Eventually.of_forall (fun i => by rw [y]; simp)
  have hFt (s : ℝ) : Tendsto (fun i => F (0 + d*q i * shape s) / F (q i))
      L (𝓝 (Real.exp s)) := by
    simp only [y]
    have he : Real.exp (-ξ*s) ^ (-1/ξ) = Real.exp s := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp
    simpa only [he] using hF (Real.exp (-ξ*s)) (Real.exp_pos _)
  have hGt (s : ℝ) : Tendsto (fun i => G (0 + d*q i * shape s) / F (0 + d*q i * shape s))
      L (𝓝 K) := by
    simpa only [y] using hG (Real.exp (-ξ*s)) (Real.exp_pos _)
  have h := quantileAtMultiple (center := fun _ => 0) hm hK hM hp hFq hsign hs hc hb hq hu hFt hGt
  have val : d * shape (Real.log m - Real.log K) = (K/m) ^ ξ := by
    rw [Real.rpow_def_of_pos (div_pos hK hm), Real.log_div hK.ne' hm.ne']
    dsimp [shape]
    rw [← mul_assoc, hd, one_mul]
    congr 1
    ring
  have h' := (tendsto_const_nhds (x := d)).mul h
  rw [val] at h'
  apply h'.congr'
  filter_upwards [hsign] with i hi
  have hdn : d ≠ 0 := (mul_ne_zero_iff.mp hi.ne').1
  have hqn : q i ≠ 0 := (mul_ne_zero_iff.mp hi.ne').2
  field_simp
  ring

/-- A common parametrization of the test thresholds in the three domains.
The baseline quantile corresponds to test index zero. The Gumbel parametrization
is the identity. The power parametrization used above is `d exp(-ξs)`. -/
structure TailChart (I : Type*) (L : Filter I) (F : ℝ → ℝ) where
  p : I → ℝ
  q : I → ℝ
  center : I → ℝ
  scale : I → ℝ
  shape : ℝ → ℝ
  p_pos : ∀ᶠ i in L, 0 < p i
  Fq_pos : ∀ᶠ i in L, 0 < F (q i)
  scale_pos : ∀ᶠ i in L, 0 < scale i
  mono : StrictMono shape
  continuous : Continuous shape
  at_zero : ∀ᶠ i in L, center i + scale i * shape 0 = q i
  quantile : ∀ᶠ i in L, QuantileCut F (p i) (q i)
  test : ∀ s, Tendsto (fun i => F (center i + scale i * shape s) / F (q i))
    L (𝓝 (Real.exp s))

namespace TailChart

variable {F G : ℝ → ℝ} (C : TailChart I L F)

/-- Conditional-to-baseline tail equivalence, evaluated at the test thresholds. -/
def TailRatio (G : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ s, Tendsto (fun i => G (C.center i + C.scale i * C.shape s) /
    F (C.center i + C.scale i * C.shape s)) L (𝓝 K)

theorem selfRatio : C.TailRatio F 1 := by
  intro s
  apply tendsto_const_nhds.congr'
  filter_upwards [(C.test s).eventually_const_lt (Real.exp_pos s)] with i hi
  have hne : F (C.center i + C.scale i * C.shape s) ≠ 0 := by
    rintro he
    simp [he] at hi
  simp [hne]

/-- The reference CDF at its quantile has the same first-order probability
as the level itself, including levels inside jumps. -/
theorem level : Tendsto (fun i => F (C.q i) / C.p i) L (𝓝 1) := by
  apply cdfAtQuantile C.Fq_pos C.quantile _ _ C.test
  · intro s hs
    filter_upwards [C.at_zero, C.scale_pos] with i hi hpos
    rw [← hi]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (C.mono hs) hpos) _
  · intro s hs
    filter_upwards [C.at_zero, C.scale_pos] with i hi hpos
    rw [← hi]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (C.mono hs) hpos) _

/-- At the level `1/T`, the scaled conditional CDF at a test threshold is
the pointwise intensity entering (9.41). -/
theorem poissonIntensity (T : I → ℝ) (hp : ∀ᶠ i in L, C.p i = (T i)⁻¹)
    {K : ℝ} (hG : C.TailRatio G K) (s : ℝ) :
    Tendsto (fun i => T i * G (C.center i + C.scale i * C.shape s)) L (𝓝 (K * Real.exp s)) := by
  have h := (conditionalRatio (Real.exp_pos s) (hG s) (C.test s)).mul C.level
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [hp, C.Fq_pos] with i hi hf
  rw [div_mul_div_cancel₀ hf.ne', hi, div_inv_eq_mul, mul_comm]

theorem multiple {K m : ℝ} {multiplier u : I → ℝ} (hk : 0 < K) (hm : 0 < m)
    (hG : C.TailRatio G K) (hM : Tendsto multiplier L (𝓝 m))
    (hu : ∀ᶠ i in L, QuantileCut G (multiplier i * C.p i) (u i)) :
    Tendsto (fun i => (u i - C.center i) / C.scale i) L
      (𝓝 (C.shape (Real.log m - Real.log K))) :=
  quantileAtMultiple hm hk hM C.p_pos C.Fq_pos C.scale_pos C.mono C.continuous
    C.at_zero C.quantile hu C.test hG

/-- Lemma 9.2(iii) for both multipliers along an arbitrary filter. The ratio
on the right becomes the logarithmic or power spacing ratio when the
corresponding shape is substituted. -/
theorem spacingRatio {m l : ℝ} {M N u v : I → ℝ} (hm : 0 < m) (hl : 0 < l)
    (hl1 : l ≠ 1) (hM : Tendsto M L (𝓝 m)) (hN : Tendsto N L (𝓝 l))
    (hu : ∀ᶠ i in L, QuantileCut F (M i * C.p i) (u i))
    (hv : ∀ᶠ i in L, QuantileCut F (N i * C.p i) (v i)) :
    Tendsto (fun i => (u i - C.q i) / (v i - C.q i)) L
      (𝓝 ((C.shape (Real.log m)-C.shape 0) / (C.shape (Real.log l)-C.shape 0))) := by
  have hu' : Tendsto (fun i => (u i-C.center i)/C.scale i) L (𝓝 (C.shape (Real.log m))) := by
    simpa using C.multiple zero_lt_one hm C.selfRatio hM hu
  have hv' : Tendsto (fun i => (v i-C.center i)/C.scale i) L (𝓝 (C.shape (Real.log l))) := by
    simpa using C.multiple zero_lt_one hl C.selfRatio hN hv
  have hq' : Tendsto (fun i => (C.q i-C.center i)/C.scale i) L (𝓝 (C.shape 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [C.at_zero, C.scale_pos] with i hi hpos
    rw [← hi]
    field_simp
  have hd := sub_ne_zero.mpr (C.mono.injective.ne (Real.log_ne_zero_of_pos_of_ne_one hl hl1))
  exact ExtremalQR.Tails.ratioOfNormalized L _ _ _ (C.scale_pos.mono (fun _ h => h.ne'))
    ((hu'.sub hq').congr (fun i => by ring)) ((hv'.sub hq').congr (fun i => by ring)) hd

/-- Lemma 9.2(ii). A conditional spacing between `p` and `m p` is equivalent
to the baseline spacing between `p/K` and `m p/K`. Allowing `m` to vary
along the filter covers convergent sequences of multipliers. -/
theorem conditionalSpacingEquivalence {m K : ℝ} {M y ym v vm : I → ℝ}
    (hK : 0 < K) (hm : 0 < m) (hm1 : m ≠ 1)
    (hM : Tendsto M L (𝓝 m)) (hG : C.TailRatio G K)
    (hy : ∀ᶠ i in L, QuantileCut G (C.p i) (y i))
    (hym : ∀ᶠ i in L, QuantileCut G (M i * C.p i) (ym i))
    (hv : ∀ᶠ i in L, QuantileCut F (C.p i / K) (v i))
    (hvm : ∀ᶠ i in L, QuantileCut F ((M i * C.p i) / K) (vm i)) :
    Tendsto (fun i => (ym i - y i) / (vm i - v i)) L (𝓝 1) := by
  have htop := C.multiple hK hm hG hM hym
  have hbottom : Tendsto (fun i => (y i-C.center i)/C.scale i) L (𝓝 (C.shape (-Real.log K))) := by
    have hcut : ∀ᶠ i in L, QuantileCut G ((fun _ : I => (1 : ℝ)) i * C.p i) (y i) := by simpa using hy
    simpa using C.multiple hK zero_lt_one hG tendsto_const_nhds hcut
  have hvc : ∀ᶠ i in L, QuantileCut F ((1/K) * C.p i) (v i) := by
    simpa only [one_div, div_eq_inv_mul, mul_one] using hv
  have hv' : Tendsto (fun i => (v i-C.center i)/C.scale i) L (𝓝 (C.shape (-Real.log K))) := by
    simpa [one_div] using C.multiple zero_lt_one (div_pos zero_lt_one hK) C.selfRatio
      (tendsto_const_nhds (x := 1/K)) hvc
  have hvmc : ∀ᶠ i in L, QuantileCut F ((M i / K) * C.p i) (vm i) := by
    simpa only [div_mul_eq_mul_div] using hvm
  have hvm' := C.multiple zero_lt_one (div_pos hm hK) C.selfRatio (hM.div_const K) hvmc
  have hd : C.shape (Real.log m-Real.log K) ≠ C.shape (-Real.log K) := by
    apply C.mono.injective.ne
    exact fun hh => (Real.log_ne_zero_of_pos_of_ne_one hm hm1) (by linarith)
  apply ExtremalQR.Tails.equivalentSpacings L _ _ _ _ _ _ (C.scale_pos.mono (fun _ h => h.ne'))
    hd htop hbottom _ hv'
  simpa [Real.log_div hm.ne' hK.ne'] using hvm'

end TailChart

open ExtremalQR.Classification

/-- Quantiles at positive probabilities tending to zero approach the specified
lower endpoint. This permits evaluation of the CDF tail assumptions at the
actual quantile, even if the CDF has jumps. -/
theorem quantileToEndpoint {e : Endpoint} {F : ℝ → ℝ} (r : Reference e F)
    {p q : I → ℝ} (hp : Tendsto p L (𝓝[>] (0 : ℝ)))
    (hq : ∀ᶠ i in L, QuantileCut F (p i) (q i)) : Tendsto q L e.filter := by
  obtain ⟨hpz, hpPos⟩ := tendsto_nhdsWithin_iff.mp hp
  have he (b : ℝ) (hb : e.above b) : ∀ᶠ i in L, q i ≤ b := by
    filter_upwards [hpz.eventually_lt_const ((r.positive b).mpr hb), hq] with i hpi hqi
    exact le_of_not_gt (fun h => (not_le_of_gt hpi) (hqi.below b h))
  cases e with
  | negInf => exact tendsto_atBot.mpr (fun b => he b trivial)
  | zero =>
    have hpos : ∀ᶠ i in L, 0 < q i := by
      filter_upwards [hpPos, hq] with i hpi hqi
      have hw := r.vanishes.eventually_lt_const (show 0 < p i from hpi)
      obtain ⟨w,hfw,hwpos⟩ := (hw.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      exact hwpos.trans_le (le_of_not_gt (fun h => (not_le_of_gt (hqi.above w h)) hfw.le))
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.mpr ⟨?_,?_⟩, hpos⟩
    · intro b hb
      exact hpos.mono (fun _ h => hb.trans h)
    · intro b hb
      exact (he (b/2) (by change 0 < b/2; linarith)).mono
        (fun _ h => h.trans_lt (by linarith))

/-- CDF tail tests at arbitrary thresholds above the reference endpoint.
The constructors below give their additive and multiplicative forms from
equation (3.1). -/
structure Domain (e : Endpoint) (F : ℝ → ℝ) where
  center : ℝ → ℝ
  scale : ℝ → ℝ
  shape : ℝ → ℝ
  scale_pos : ∀ᶠ z in e.filter, 0 < scale z
  mono : StrictMono shape
  continuous : Continuous shape
  at_zero : ∀ z, center z + scale z * shape 0 = z
  test : ∀ s, Tendsto (fun z => F (center z + scale z * shape s) / F z)
    e.filter (𝓝 (Real.exp s))

namespace Domain

variable {e : Endpoint} {F G : ℝ → ℝ} (D : Domain e F) (r : Reference e F)
    {p q : I → ℝ} (hp : Tendsto p L (𝓝[>] (0 : ℝ)))
    (hq : ∀ᶠ i in L, QuantileCut F (p i) (q i))

/-- The CDF tests in (3.1) supply the chart at the baseline quantile. -/
def atQuantile : TailChart I L F where
  p := p
  q := q
  center := fun i => D.center (q i)
  scale := fun i => D.scale (q i)
  shape := D.shape
  p_pos := (tendsto_nhdsWithin_iff.mp hp).2
  Fq_pos := (tendsto_nhdsWithin_iff.mp (r.small.comp (quantileToEndpoint r hp hq))).2
  scale_pos := (quantileToEndpoint r hp hq).eventually D.scale_pos
  mono := D.mono
  continuous := D.continuous
  at_zero := Eventually.of_forall (fun i => D.at_zero (q i))
  quantile := hq
  test s := (D.test s).comp (quantileToEndpoint r hp hq)

/-- Pointwise tail equivalence in R1 transfers to the same thresholds. -/
theorem ratioAtQuantile {K : ℝ} (eqv : Tendsto (fun z => G z / F z) e.filter (𝓝 K)) :
    (D.atQuantile r hp hq).TailRatio G K :=
  fun s => eqv.comp ((r.test (Real.exp_pos s) (D.test s)).comp (quantileToEndpoint r hp hq))

include D r hp hq in
/-- At the reference level `1/T`, any cutoff `w(z)` whose baseline CDF
ratio tends to `h` has limiting conditional intensity `K*h`. Thus the
pointwise step in (9.41) follows directly from R1 and (3.1). -/
theorem intensityAtTest (T : I → ℝ) (hT : ∀ᶠ i in L, p i = (T i)⁻¹)
    {K h : ℝ} (w : ℝ → ℝ) (hh : 0 < h)
    (tail : Tendsto (fun z => F (w z) / F z) e.filter (𝓝 h))
    (eqv : Tendsto (fun z => G z / F z) e.filter (𝓝 K)) :
    Tendsto (fun i => T i * G (w (q i))) L (𝓝 (K*h)) := by
  have hqt := quantileToEndpoint r hp hq
  have hscale := conditionalRatio hh (eqv.comp ((r.test hh tail).comp hqt)) (tail.comp hqt)
  have hest := hscale.mul (D.atQuantile r hp hq).level
  rw [mul_one] at hest
  apply hest.congr'
  filter_upwards [hT, (D.atQuantile r hp hq).Fq_pos] with i hi hfi
  change 0 < F (q i) at hfi
  change G (w (q i)) / F (q i) * (F (q i) / p i) = T i * G (w (q i))
  rw [div_mul_div_cancel₀ hfi.ne',hi,div_inv_eq_mul,mul_comm]

/-- In type 1 the auxiliary scale and additive thresholds in (3.1) give
the domain data directly. -/
def gumbel (a : ℝ → ℝ) (ha : ∀ᶠ z in e.filter, 0 < a z)
    (domain : ∀ s : ℝ, Tendsto (fun z => F (z + a z * s) / F z) e.filter (𝓝 (Real.exp s))) :
    Domain e F where
  center := id
  scale := a
  shape := id
  mono := strictMono_id
  continuous := continuous_id
  scale_pos := ha
  at_zero := by simp
  test := domain

/-- In the power domains `d = ±1` records the sign of the reference
quantile. The map `s ↦ d exp(-ξs)` is strictly increasing for both types. -/
noncomputable def power (ξ d : ℝ) (types : (d = 1 ∧ ξ < 0) ∨ (d = -1 ∧ 0 < ξ))
    (hsign : ∀ᶠ z in e.filter, 0 < d*z)
    (domain : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z) / F z) e.filter (𝓝 (v ^ (-1/ξ)))) :
    Domain e F where
  center := fun _ => 0
  scale := fun z => d*z
  shape := fun s => d * Real.exp (-ξ*s)
  scale_pos := hsign
  mono := by
    intro s t hst
    rcases types with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simpa using Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst (neg_pos.mpr h))
    · simp only [neg_one_mul, neg_lt_neg_iff, Real.exp_lt_exp]
      exact mul_lt_mul_of_neg_left hst (neg_neg_of_pos h)
  continuous := by fun_prop
  at_zero := by rcases types with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  test := by
    intro s
    have hξ : ξ ≠ 0 := by rcases types with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
    have hd : d*d = 1 := by rcases types with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
    have hy (z : ℝ) : 0 + d*z*(d*Real.exp (-ξ*s)) = Real.exp (-ξ*s)*z := by
      linear_combination (z * Real.exp (-ξ*s)) * hd
    have he : Real.exp (-ξ*s) ^ (-1/ξ) = Real.exp s := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp
    simpa only [hy, he] using domain (Real.exp (-ξ*s)) (Real.exp_pos _)

include r in
/-- If two CDFs are tail-equivalent, the second has the same tail limits
at each test threshold when the reference normalization is used. For the
power domains this is closure of the domain of attraction under tail
equivalence, as asserted in Lemma 9.2(i). -/
theorem transferTailTest (w : ℝ → ℝ) {h K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (eqv : Tendsto (fun z => G z / F z) e.filter (𝓝 K))
    (tail : Tendsto (fun z => F (w z)/F z) e.filter (𝓝 h)) :
    Tendsto (fun z => G (w z)/G z) e.filter (𝓝 h) := by
  have hnum := conditionalRatio hh (eqv.comp (r.test hh tail)) tail
  simpa [hK.ne'] using ExtremalQR.Tails.ratioOfNormalized e.filter _ _ _
    ((tendsto_nhdsWithin_iff.mp r.small).2.mono (fun _ he => ne_of_gt he)) hnum eqv hK.ne'

include r in
/-- In a Gumbel tail the auxiliary scale is small relative to the absolute
threshold. At a finite endpoint tests arbitrarily far to the left still
have positive CDF. At an infinite endpoint tests arbitrarily far to the
right still have negative thresholds eventually. -/
theorem gumbelScaleSmall {a : ℝ → ℝ} (ha : ∀ᶠ z in e.filter, 0 < a z)
    (domain : ∀ s : ℝ, Tendsto (fun z => F (z+a z*s)/F z) e.filter (𝓝 (Real.exp s))) :
    Tendsto (fun z => a z / z) e.filter (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have test (s : ℝ) := r.test (Real.exp_pos s) (domain s)
  cases e with
  | zero =>
    have hz : ∀ᶠ z in Endpoint.zero.filter, 0 < z :=
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
    filter_upwards [hz, ha, (test (-1/ε)).eventually hz] with z hp hau he
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hau hp), div_lt_iff₀ hp]
    change 0 < z + a z * (-1/ε) at he
    field_simp [hε.ne'] at he
    linarith
  | negInf =>
    have hz : ∀ᶠ z in Endpoint.negInf.filter, z < 0 := eventually_lt_atBot 0
    filter_upwards [hz, ha, (test (1/ε)).eventually hz] with z hn hau he
    rw [Real.dist_eq, sub_zero, abs_of_neg (div_neg_of_pos_of_neg hau hn), ← neg_div,
      div_lt_iff_of_neg hn]
    field_simp [hε.ne'] at he
    have hnum := (div_lt_iff₀ hε).mp he
    linarith

include r hp hq in
/-- In a Gumbel tail the baseline and conditional quantiles are slowly
varying in the multiplicative sense. Their additive difference remains
visible when scaled by the smaller auxiliary function. -/
theorem gumbelQuantileRatio {a : ℝ → ℝ} {G : ℝ → ℝ} {K m : ℝ}
    (hK : 0 < K) (hm : 0 < m)
    (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K))
    (ha : ∀ᶠ z in e.filter, 0<a z)
    (domain : ∀ s : ℝ, Tendsto (fun z => F (z+a z*s)/F z) e.filter (𝓝 (Real.exp s)))
    {M u : I → ℝ} (hM : Tendsto M L (𝓝 m))
    (hu : ∀ᶠ i in L, QuantileCut G (M i*p i) (u i)) :
    Tendsto (fun i => u i / q i) L (𝓝 1) := by
  let C := (gumbel a ha domain).atQuantile r hp hq
  have hG : C.TailRatio G K := (gumbel a ha domain).ratioAtQuantile r hp hq eqv
  have hy : Tendsto (fun i => (u i-q i)/a (q i)) L (𝓝 (Real.log m-Real.log K)) :=
    C.multiple hK hm hG hM hu
  have hqend := quantileToEndpoint r hp hq
  have hscale := (gumbelScaleSmall r ha domain).comp hqend
  have hn : ∀ᶠ z in e.filter, z ≠ 0 := by
    cases e with
    | zero =>
      filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with z hz using ne_of_gt hz
    | negInf => exact (eventually_lt_atBot (0:ℝ)).mono (fun _ h => ne_of_lt h)
  have h := (hy.mul hscale).add (tendsto_const_nhds (x := (1:ℝ)))
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [hqend.eventually hn, hqend.eventually ha] with i hq' ha'
  change (u i-q i)/a (q i)*(a (q i)/q i)+1 = u i/q i
  rw [div_mul_div_cancel₀ ha'.ne',sub_div,div_self hq',sub_add_cancel]

end Domain

end ExtremalQR.TailQuantiles
