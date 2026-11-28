import ExtremalQR.LocalQuantiles
import ExtremalQR.QuantileCDF

/-! For a scalar response the number of observations below a cutoff determines
whether a minimizing sample quantile can exceed it. The conditional CDF expansion,
specialized to an intercept, supplies the centering for this binomial count.
This proves (5.4) for all three tail types with the population spacing in (5.2). -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology
namespace ExtremalQR.QuantileCDF
open ExtremalQR.Curvature ExtremalQR.Intermediate ExtremalQR.Inversion

/-- The Gaussian CDF limit of every intermediate-order minimizing intercept.
R3(ii) is imposed at fixed multipliers of the quantile probability, including
when the tail index is zero. -/
theorem iid_intermediate_all_tails {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (ν : ProbabilityMeasure ℝ) (Q : ℝ → ℝ)
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), QuantileCut (fun y => ν.toMeasure.real (Iic y)) u (Q u))
    (diff : ∀ᶠ u in 𝓝[>] (0:ℝ), DifferentiableAt ℝ Q u)
    (positive : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < deriv Q u)
    {ξ : ℝ} (rv : ∀ s : ℝ, 0 < s → Tendsto (fun u => deriv Q (s*u)/deriv Q u)
      (𝓝[>] 0) (𝓝 (s^(-ξ-1))))
    (T : ℕ → ℕ) (τ : ℕ → ℝ) (Y : ∀ n, Fin (T n) → Ω → ℝ)
    (hmY : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) P.toMeasure)
    (law : ∀ n i, P.toMeasure.map (Y n i) = ν.toMeasure)
    (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ))) (hN : Tendsto (fun n => τ n * (T n : ℝ)) atTop atTop)
    (z : ℕ → Ω → ℝ) (hmin : ∀ n ω y,
      (∑ i, Extreme.checkLoss (τ n) (Y n i ω-z n ω)) ≤ ∑ i, Extreme.checkLoss (τ n) (Y n i ω-y))
    {m : ℝ} (hm : 1 < m) (v : ℝ) :
    Tendsto (fun n => P.toMeasure.real {ω | Real.sqrt (τ n*T n)/(Q (m*τ n)-Q (τ n)) *
      (z n ω-Q (τ n)) ≤ v}) atTop
      (𝓝 (cdf (gaussianReal 0 ⟨((curvature m ξ)⁻¹)^2,sq_nonneg _⟩) v)) := by
  let D : QuantileDensities Q (fun (_ : Unit) => Q) (fun _ => 1) ξ := {
    differentiable := diff.mono fun _ h => ⟨h,fun _ => h⟩
    positive := positive
    variation := rv
    equivalent := by
      intro ε hε
      filter_upwards [positive] with u hu x
      simpa [div_self hu.ne'] using hε }
  let c := curvature m ξ
  let N := fun n => τ n*(T n : ℝ)
  let L := fun n => Real.sqrt (N n)
  let gap := fun n => Q (m*τ n)-Q (τ n)
  let y := fun n => Q (τ n) + v*gap n/L n
  let p := fun n => ν.toMeasure.real (Iic (y n))
  have hL : Tendsto L atTop atTop := by
    simp only [L,Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
  have hmain : Tendsto (fun n => L n * (p n/τ n - 1)) atTop (𝓝 (v*c)) := by
    simpa [p,y,gap,c] using D.local_cdf (fun _ y => ν.toMeasure.real (Iic y))
      (cut.mono fun _ h _ => h) (x := fun _ => ()) hτ hL tendsto_const_nhds zero_lt_one hm
      (tendsto_const_nhds (x := v))
  obtain ⟨h0,hpos⟩ := tendsto_nhdsWithin_iff.mp hτ
  have hLpos := hL.eventually_gt_atTop 0
  have hratio : Tendsto (fun n => p n/τ n) atTop (𝓝 1) := by
    apply (show Tendsto (fun n => L n * (p n/τ n-1)/L n + 1) atTop (𝓝 1) by
      simpa using (hmain.div_atTop hL).add_const 1).congr'
    filter_upwards [hLpos] with n hn
    field_simp [hn.ne']
  have hsmall : Tendsto p atTop (𝓝 0) := by
    apply (show Tendsto (fun n => p n/τ n*τ n) atTop (𝓝 0) by simpa using hratio.mul h0).congr'
    filter_upwards [hpos] with n hn
    exact div_mul_cancel₀ _ (ne_of_gt (show 0<τ n from hn))
  have hpT : Tendsto (fun n => p n*(T n : ℝ)) atTop atTop := by
    apply (hN.atTop_mul_pos zero_lt_one hratio).congr'
    filter_upwards [hpos] with n hn
    field_simp [ne_of_gt (show 0<τ n from hn)]
    ring
  have hvalid : ∀ᶠ n in atTop, 0 < T n ∧ 0 < p n := by
    filter_upwards [hpT.eventually_gt_atTop 0] with n hn
    constructor
    · apply Nat.pos_of_ne_zero
      intro he
      simp [he] at hn
    · exact pos_of_mul_pos_left hn (Nat.cast_nonneg _)
  have hthr : Tendsto (fun n => (τ n*(T n : ℝ)-p n*T n)/Real.sqrt (p n*T n)) atTop (𝓝 (-(v*c))) := by
    have hr : Tendsto (fun n => Real.sqrt (p n/τ n)) atTop (𝓝 1) := by
      simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hratio
    apply (show Tendsto (fun n => -(L n*(p n/τ n-1))/Real.sqrt (p n/τ n)) atTop (𝓝 (-(v*c))) by
      simpa using hmain.neg.div hr one_ne_zero).congr'
    filter_upwards [hvalid,hpos] with n hn hpn
    have hτn : 0 < τ n := hpn
    have hNn : 0 < N n := mul_pos hτn (Nat.cast_pos.mpr hn.1)
    have hLn : 0 < L n := Real.sqrt_pos.mpr hNn
    have hroot : Real.sqrt (p n*T n) = L n*Real.sqrt (p n/τ n) := by
      rw [← Real.sqrt_mul hNn.le]
      congr 1
      dsimp [N]
      field_simp [hτn.ne']
      ring
    rw [hroot]
    have hsq : (L n)^2 = τ n*T n := Real.sq_sqrt hNn.le
    rw [← div_div, div_left_inj' (Real.sqrt_pos.mpr (div_pos hn.2 hτn)).ne', eq_div_iff hLn.ne']
    field_simp only [hτn.ne']
    linear_combination (τ n-p n)*hsq
  obtain ⟨j,hj⟩ := eventually_atTop.mp hvalid
  let f := fun n : ℕ => n+j
  have hf : Tendsto f atTop atTop := tendsto_add_atTop_nat _
  have valid (n) := hj (f n) (Nat.le_add_left _ _)
  have hcount : Tendsto (fun n => P.toMeasure.real {ω | z n ω ≤ y n}) atTop
      (𝓝 ((gaussianReal 0 1).real (Ici (-(v*c))))) := by
    apply (tendsto_add_atTop_iff_nat j).mp
    exact iid_intermediate_optimizer_cdf P ν (T ∘ f) (p ∘ f) (τ ∘ f) (y ∘ f)
      (fun n => Y (f n)) (fun n => hmY (f n)) (fun n => hi (f n)) (fun n => law (f n))
      (fun _ => rfl) (fun n => (valid n).1) (fun n => (valid n).2) (fun _ => measureReal_le_one)
      (hsmall.comp hf) (hpT.comp hf) (z ∘ f) (fun n => hmin (f n)) (-(v*c)) (hthr.comp hf)
  have hc : 0 < c := curvature_pos hm ξ
  have hgauss : (gaussianReal 0 1).real (Ici (-(v*c))) =
      cdf (gaussianReal 0 ⟨(c⁻¹)^2,sq_nonneg _⟩) v := by
    have hmapp : (gaussianReal 0 1).map ((-c⁻¹) * ·) = gaussianReal 0 ⟨(c⁻¹)^2,sq_nonneg _⟩ := by
      simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-c⁻¹))
    rw [cdf_eq_real, ← hmapp]
    simp only [measureReal_def]
    rw [Measure.map_apply (show Measurable (fun u : ℝ => -c⁻¹*u) from measurable_id.const_mul _) measurableSet_Iic]
    congr 2
    ext u
    change -(v*c) ≤ u ↔ -c⁻¹*u ≤ v
    rw [show -c⁻¹*u = (-u)/c by ring,div_le_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [← hgauss]
  apply hcount.congr'
  filter_upwards [D.gap_positive hτ hm,hLpos] with n hgap hLn
  apply congrArg P.toMeasure.real
  ext ω
  change z n ω ≤ Q (τ n)+v*gap n/L n ↔ L n/gap n*(z n ω-Q (τ n)) ≤ v
  rw [← sub_le_iff_le_add',le_div_iff₀ hLn,div_mul_eq_mul_div,div_le_iff₀ hgap,mul_comm (L n)]

end ExtremalQR.QuantileCDF
