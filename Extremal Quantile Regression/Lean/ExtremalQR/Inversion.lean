import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-! # Inverting the conditional tail

For the classification of the tail multiplier we may choose the quantile levels ourselves.
We take the level to be the reference CDF evaluated at a threshold tending to its lower
endpoint. The conditional quantile is then bracketed by testing the conditional CDF on
either side of its prospective limit. This argument allows jumps in either CDF.
-/

namespace ExtremalQR.Inversion
open Filter Set
open scoped Topology

/-- Cut properties of the generalized inverse at a level strictly between zero and one. -/
structure QuantileCut (F : ℝ → ℝ) (p q : ℝ) : Prop where
  below : ∀ y < q, F y ≤ p
  above : ∀ y > q, p < F y

/-- The paper takes the infimum of the strict upper-level set. -/
theorem quantileCut_sInf {F : ℝ → ℝ} (hF : Monotone F) (p : ℝ)
    (hne : {y | p < F y}.Nonempty) (hb : BddBelow {y | p < F y}) :
    QuantileCut F p (sInf {y | p < F y}) := by
  constructor
  · intro y hy
    exact le_of_not_gt (fun h => (not_lt_of_ge (csInf_le hb h)) hy)
  · intro y hy
    obtain ⟨b, hb', hby⟩ := (csInf_lt_iff hb hne).mp hy
    exact lt_of_lt_of_le hb' (hF hby.le)

private theorem tendsto_of_brackets {A : Type*} {L : Filter A} {g : A → ℝ}
    {shape : ℝ → ℝ} {z : ℝ} (hc : ContinuousAt shape z)
    (hlo : ∀ s < z, ∀ᶠ a in L, shape s ≤ g a)
    (hhi : ∀ s > z, ∀ᶠ a in L, g a ≤ shape s) :
    Tendsto g L (𝓝 (shape z)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have he : ∀ᶠ s in 𝓝[<] z, b < shape s :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hb
    obtain ⟨s, hbs, hsz⟩ := (he.and (self_mem_nhdsWithin : Iio z ∈ 𝓝[<] z)).exists
    exact (hlo s hsz).mono fun a ha => hbs.trans_le ha
  · intro b hb
    have he : ∀ᶠ s in 𝓝[>] z, shape s < b :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hb
    obtain ⟨s, hsb, hzs⟩ := (he.and (self_mem_nhdsWithin : Ioi z ∈ 𝓝[>] z)).exists
    exact (hhi s hzs).mono fun a ha => ha.trans_lt hsb

/-- At a reference level `p`, if the conditional CDF at test point `s` is asymptotic
to `p * K * exp s`, its normalized quantile tends to the test point at `s = -log K`. -/
theorem invertConditional {A : Type*} {L : Filter A} {F : ℝ → ℝ}
    {p q center scale : A → ℝ} {shape : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hc : Continuous shape) (hp : ∀ᶠ a in L, 0 < p a)
    (hs : ∀ᶠ a in L, 0 < scale a) (hq : ∀ᶠ a in L, QuantileCut F (p a) (q a))
    (hlim : ∀ s : ℝ, Tendsto
      (fun a => F (center a + scale a * shape s) / p a) L (𝓝 (K * Real.exp s))) :
    Tendsto (fun a => (q a - center a) / scale a) L (𝓝 (shape (-Real.log K))) := by
  have hid : K * Real.exp (-Real.log K) = 1 := by
    rw [Real.exp_neg, Real.exp_log hK, mul_inv_cancel₀ hK.ne']
  apply tendsto_of_brackets hc.continuousAt
  · intro s hs'
    have hlt : K * Real.exp s < 1 := by
      rw [← hid]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs') hK
    filter_upwards [(hlim s).eventually_lt_const hlt, hp, hs, hq] with a ha hp' hs'' hq'
    have hy : F (center a + scale a * shape s) < p a := by simpa using (div_lt_iff₀ hp').mp ha
    have hb : center a + scale a * shape s ≤ q a :=
      le_of_not_gt (fun hh => (not_le_of_gt (hq'.above _ hh)) hy.le)
    apply (le_div_iff₀ hs'').mpr
    linarith [mul_comm (scale a) (shape s)]
  · intro s hs'
    have hlt : 1 < K * Real.exp s := by
      rw [← hid]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs') hK
    filter_upwards [(hlim s).eventually_const_lt hlt, hp, hs, hq] with a ha hp' hs'' hq'
    have hy : p a < F (center a + scale a * shape s) := by simpa using (lt_div_iff₀ hp').mp ha
    have hb : q a ≤ center a + scale a * shape s :=
      le_of_not_gt (fun hh => (not_le_of_gt hy) (hq'.below _ hh))
    apply (div_le_iff₀ hs'').mpr
    linarith [mul_comm (scale a) (shape s)]

/-- R1 and (3.1) are ratios with different denominators. Their product gives the
conditional CDF at the test point, relative to the level used to define the quantile. -/
theorem conditionalRatio {A : Type*} {L : Filter A} {F G : ℝ → ℝ} {y z : A → ℝ}
    {K r : ℝ} (hr : 0 < r)
    (hG : Tendsto (fun t => G (y t) / F (y t)) L (𝓝 K))
    (hF : Tendsto (fun t => F (y t) / F (z t)) L (𝓝 r)) :
    Tendsto (fun t => G (y t) / F (z t)) L (𝓝 (K * r)) := by
  apply (hG.mul hF).congr'
  filter_upwards [hF.eventually_const_lt hr] with t ht
  have hn : F (y t) ≠ 0 := fun h => by simp [h] at ht
  field_simp [hn]

/-- Scalar inversion in the Gumbel domain using the additive tests in (3.1). -/
theorem gumbelQuantile {A : Type*} {L : Filter A} {F G a q : ℝ → ℝ} {z : A → ℝ}
    {K : ℝ} (hK : 0 < K) (hp : ∀ᶠ t in L, 0 < F (z t))
    (hs : ∀ᶠ t in L, 0 < a (z t))
    (hq : ∀ᶠ t in L, QuantileCut G (F (z t)) (q (F (z t))))
    (hF : ∀ s : ℝ, Tendsto (fun t => F (z t + a (z t) * s) / F (z t)) L (𝓝 (Real.exp s)))
    (hG : ∀ s : ℝ, Tendsto (fun t => G (z t + a (z t) * s) / F (z t + a (z t) * s))
      L (𝓝 K)) :
    Tendsto (fun t => (q (F (z t)) - z t) / a (z t)) L (𝓝 (-Real.log K)) :=
  invertConditional (shape := id) hK continuous_id hp hs hq
    (fun s => conditionalRatio (Real.exp_pos _) (hG s) (hF s))

/-- Scalar inversion in both power domains. The sign `d = ±1` makes `d * z`
positive regardless of which lower endpoint is used. -/
theorem powerQuantile {A : Type*} {L : Filter A} {F G q : ℝ → ℝ} {z : A → ℝ}
    {K ξ d : ℝ} (hK : 0 < K) (hξ : ξ ≠ 0) (hd : d * d = 1)
    (hp : ∀ᶠ t in L, 0 < F (z t)) (hs : ∀ᶠ t in L, 0 < d * z t)
    (hq : ∀ᶠ t in L, QuantileCut G (F (z t)) (q (F (z t))))
    (hF : ∀ v : ℝ, 0 < v → Tendsto (fun t => F (v * z t) / F (z t)) L (𝓝 (v ^ (-1 / ξ))))
    (hG : ∀ v : ℝ, 0 < v → Tendsto (fun t => G (v * z t) / F (v * z t)) L (𝓝 K)) :
    Tendsto (fun t => q (F (z t)) / z t) L (𝓝 (K ^ ξ)) := by
  let shape := fun s : ℝ => d * Real.exp (-ξ * s)
  have hc : Continuous shape := by dsimp [shape]; fun_prop
  have ht : ∀ s : ℝ, Tendsto (fun t => G (0 + d * z t * shape s) / F (z t)) L
      (𝓝 (K * Real.exp s)) := by
    intro s
    let v := Real.exp (-ξ * s)
    have hv : 0 < v := Real.exp_pos _
    have he : v ^ (-1 / ξ) = Real.exp s := by
      rw [Real.rpow_def_of_pos hv, Real.log_exp]
      congr 1
      field_simp
    have h := conditionalRatio (Real.rpow_pos_of_pos hv _) (hG v hv) (hF v hv)
    rw [he] at h
    convert h using 2 with t
    have hy : 0 + d * z t * shape s = v * z t := by
      dsimp [shape, v]
      linear_combination (z t * Real.exp (-ξ * s)) * hd
    rw [hy]
  have h := invertConditional (center := fun _ => 0) (scale := fun t => d * z t)
    hK hc hp hs hq ht
  have h' := (tendsto_const_nhds (x := d)).mul h
  have he : d * shape (-Real.log K) = K ^ ξ := by
    rw [Real.rpow_def_of_pos hK]
    dsimp [shape]
    rw [← mul_assoc, hd, one_mul]
    congr 1
    ring
  rw [he] at h'
  apply h'.congr'
  filter_upwards [hs] with t ht'
  have hdn : d ≠ 0 := fun h => by simp [h] at hd
  have hzn : z t ≠ 0 := fun h => by simp [h] at ht'
  field_simp
  ring

end ExtremalQR.Inversion
