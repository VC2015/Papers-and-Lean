import ExtremalQR.LocalQuantiles
import ExtremalQR.KernelScores

/-! A regression residual contributes to Knight's remainder only when it crosses
the fitted quantile. The uniform CDF expansion controls the probability of this
event under the conditional response law, and hence the variance of the sum. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature
open ExtremalQR.Inversion ExtremalQR.Intermediate

variable {X : Type*} {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}

/-- Equation (9.50) uses the local CDF expansion jointly over the design and
bounded shifts. Compactness is needed only for the range of `K`. -/
theorem QuantileDensities.local_cdf_uniform (D : QuantileDensities Q q K ξ) (F : X → ℝ → ℝ)
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (F x) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    {p L : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hL : Tendsto L atTop atTop)
    {m : ℝ} (hm : 1 < m) (B : ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x v, |v| ≤ B →
      |L n * (F x (q x (p n) + v*(Q (m*p n)-Q (p n))/L n)/p n-1) -
        v*curvature m ξ/(K x)^ξ| < ε := by
  intro ε hε
  by_contra hn
  have hbad := not_eventually.mp hn
  simp only [not_forall,not_lt] at hbad
  obtain ⟨j,hj,h⟩ := exists_seq_forall_of_frequently hbad
  choose x v hB he using h
  have hI (n) : (K (x n),v n) ∈ (Icc lo hi) ×ˢ (Icc (-B) B) := ⟨bound _,abs_le.mp (hB n)⟩
  obtain ⟨⟨k,w⟩,hw,i,hi',hd⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hI
  have hk := continuous_fst.continuousAt.tendsto.comp hd
  have hv := continuous_snd.continuousAt.tendsto.comp hd
  have hk' := hlo.trans_le hw.1.1
  have hc := D.local_cdf F cut (x := x ∘ i) (hp.comp (hj.comp hi'.tendsto_atTop))
    (hL.comp (hj.comp hi'.tendsto_atTop)) hk hk' hm hv
  have hwgt := (hv.mul_const (curvature m ξ)).div
    ((Real.continuousAt_rpow_const k ξ (Or.inl hk'.ne')).tendsto.comp hk) (Real.rpow_pos_of_pos hk' ξ).ne'
  have hz := hc.sub hwgt
  simp only [sub_self] at hz
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
  exact (not_lt_of_ge (he (i n))) (by simpa [Real.dist_eq,Function.comp_def] using hn)

/-- A uniform version of (9.69). The interval contains every threshold crossed
by a bounded design displacement, with both endpoints evaluated under the
conditional distribution of the observed response. -/
theorem QuantileDensities.crossing_bound (D : QuantileDensities Q q K ξ)
    (κ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (κ x)]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    {p L : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hL : Tendsto L atTop atTop)
    {m B : ℝ} (hm : 1 < m) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x,
      (κ x).real (Ioc (q x (p n)-B*(Q (m*p n)-Q (p n))/L n)
        (q x (p n)+B*(Q (m*p n)-Q (p n))/L n)) ≤ C*p n/L n := by
  let c := curvature m ξ
  have hc : ContinuousOn (fun k : ℝ => B*c/k^ξ) (Icc lo hi) := by
    apply continuousOn_const.div
    · intro k hk
      exact (Real.continuousAt_rpow_const _ _ (Or.inl (hlo.trans_le hk.1).ne')).continuousWithinAt
    · exact fun k hk => (Real.rpow_pos_of_pos (hlo.trans_le hk.1) _).ne'
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨2*(1+M),?_⟩
  have hu := D.local_cdf_uniform (fun x y => (κ x).real (Iic y)) cut hlo bound hp hL hm B 1 zero_lt_one
  filter_upwards [hu,D.gap_positive hp hm,(tendsto_nhdsWithin_iff.mp hp).2,hL.eventually_gt_atTop 0]
    with n hn hg hpn hLn x
  let y := q x (p n)
  let d := B*(Q (m*p n)-Q (p n))/L n
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hB hg.le) hLn.le
  have hI : Ioc (y-d) (y+d) = Iic (y+d) \ Iic (y-d) := by ext u; simp [and_comm]
  rw [show q x (p n)-B*(Q (m*p n)-Q (p n))/L n = y-d from rfl,hI,
    measureReal_diff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
  have hpos := (abs_lt.mp (hn x B (by simp [abs_of_nonneg hB]))).2
  have hneg := (abs_lt.mp (hn x (-B) (by simp [abs_of_nonneg hB]))).1
  have hh : B*c/(K x)^ξ ≤ M := (le_abs_self _).trans (hM _ (bound x))
  change 0 < p n at hpn
  change L n * ((κ x).real (Iic (y+d))/p n-1) - B*c/(K x)^ξ < 1 at hpos
  simp only [neg_mul,neg_div,← sub_eq_add_neg,sub_neg_eq_add] at hneg
  change -1 < L n * ((κ x).real (Iic (y-d))/p n-1) + B*c/(K x)^ξ at hneg
  rw [le_div_iff₀ hLn]
  apply (div_le_iff₀ hpn).mp
  rw [sub_mul,sub_div,mul_div_right_comm,mul_div_right_comm]
  linarith only [hpos,hneg,hh]


/-- A single regression summand in (9.49), as a function of the observed design
and response. Here `b x` denotes the displacement `x'z`. -/
noncomputable def fittedRemainder (b center : X → ℝ) (a : ℝ) (z : X × ℝ) : ℝ :=
  crossingRemainder (b z.1) (a*(z.2-center z.1))

theorem measurable_fittedRemainder [MeasurableSpace X] {b center : X → ℝ} (a : ℝ)
    (hb : Measurable b) (hq : Measurable center) : Measurable (fittedRemainder b center a) := by
  let u := fun z : X × ℝ => a*(z.2-center z.1)
  have hu : Measurable u := (measurable_snd.sub (hq.comp measurable_fst)).const_mul a
  have hI : Measurable (fun z => if u z ≤ 0 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le hu measurable_const) measurable_const measurable_const
  unfold fittedRemainder crossingRemainder
  exact ((((hb.comp measurable_fst).sub hu).max measurable_const).sub
    (hu.neg.max measurable_const)).sub ((hb.comp measurable_fst).mul hI)

private theorem joint_interval_bound [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (A : Set (X × ℝ)) (hA : MeasurableSet A)
    {v : ℝ} (hv : 0 ≤ v) (hb : ∀ x, (κ x).real (Prod.mk x ⁻¹' A) ≤ v) :
    (μ ⊗ₘ κ).real A ≤ v := by
  apply ENNReal.toReal_le_of_le_ofReal hv
  rw [Measure.compProd_apply hA]
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal v ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal (hb x)
    _ = _ := by simp

/-- R3 bounds the probability of the measurable interval supporting the
actual fitted check-loss remainder, uniformly over bounded displacements. -/
theorem QuantileDensities.fitted_crossing_support [MeasurableSpace X]
    (D : QuantileDensities Q q K ξ) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    (T : ℕ → ℕ) (p : ℕ → ℝ)
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hN : Tendsto (fun n => p n*(T n : ℝ)) atTop atTop)
    (b : X → ℝ) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, |b x| ≤ B)
    (hq : ∀ n, Measurable (fun x => q x (p n))) {m : ℝ} (hm : 1 < m) :
    let L := fun n => Real.sqrt (p n*T n)
    let a := fun n => L n/(Q (m*p n)-Q (p n))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ A : Set (X × ℝ), MeasurableSet A ∧
      (μ ⊗ₘ κ).real A ≤ C*p n/L n ∧ ∀ z ∉ A, fittedRemainder b (fun x => q x (p n)) (a n) z = 0 := by
  intro L a
  let gap := fun n => Q (m*p n)-Q (p n)
  let d := fun n => B*gap n/L n
  let A := fun n => {z : X × ℝ | z.2 ∈ Ioc (q z.1 (p n)-d n) (q z.1 (p n)+d n)}
  let g := fun n => fittedRemainder b (fun x => q x (p n)) (a n)
  have hA (n) : MeasurableSet (A n) :=
    (measurableSet_lt (((hq n).comp measurable_fst).sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd (((hq n).comp measurable_fst).add_const _))
  have hL : Tendsto L atTop atTop := by
    simp only [L,Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
  obtain ⟨C,hC⟩ := D.crossing_bound (fun x => κ x) cut hlo bound hp hL hm hB
  have hP := (tendsto_nhdsWithin_iff.mp hp).2
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [hC,hL.eventually_gt_atTop 0,D.gap_positive hp hm,hP] with n hn hLn hgap hpn
  change 0 < p n at hpn
  have ha : 0 < a n := div_pos hLn hgap
  have hD : B/a n = d n := by dsimp [a,d,gap]; rw [div_div_eq_mul_div]
  have hzero (z : X × ℝ) (hz : z ∉ A n) : g n z = 0 := by
    apply crossingRemainder_zero
    intro H
    apply hz
    have lb : -B ≤ min 0 (b z.1) := le_min (by linarith) (abs_le.mp (hbB _)).1
    have ub : max 0 (b z.1) ≤ B := max_le hB (abs_le.mp (hbB _)).2
    have H1 := lb.trans_lt H.1
    have H2 := H.2.trans ub
    change -B < a n * (z.2-q z.1 (p n)) at H1
    change a n * (z.2-q z.1 (p n)) ≤ B at H2
    rw [mul_comm,← div_lt_iff₀ ha,neg_div,hD] at H1
    rw [mul_comm,← le_div_iff₀ ha,hD] at H2
    exact ⟨by linarith, by linarith⟩
  have hpr : (μ ⊗ₘ κ).real (A n) ≤ max C 0*p n/L n := by
    apply joint_interval_bound μ κ _ (hA n) (div_nonneg (mul_nonneg (le_max_right _ _) hpn.le) hLn.le)
    exact fun x => (hn x).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpn.le) hLn.le)
  exact ⟨A n,hA n,hpr,hzero⟩

/-- Lemma 9.6(ii) for independent observations with their actual conditional
response law and bounded regression design. The tail assumptions imply the
crossing bound. No restriction on the rate beyond intermediate order is needed. -/
theorem QuantileDensities.iid_remainder_variance [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω]
    (D : QuantileDensities Q q K ξ) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    (P : Measure Ω) [IsProbabilityMeasure P] (T : ℕ → ℕ) (p : ℕ → ℝ)
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hN : Tendsto (fun n => p n*(T n : ℝ)) atTop atTop)
    (Z : ∀ n, Fin (T n) → Ω → X × ℝ) (hZ : ∀ n i, Measurable (Z n i))
    (hiZ : ∀ n, iIndepFun (Z n) P) (law : ∀ n i, P.map (Z n i) = μ ⊗ₘ κ)
    (b : X → ℝ) (hb : Measurable b) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, |b x| ≤ B)
    (hq : ∀ n, Measurable (fun x => q x (p n))) {m : ℝ} (hm : 1 < m) :
    let L := fun n => Real.sqrt (p n*T n)
    let a := fun n => L n/(Q (m*p n)-Q (p n))
    Tendsto (fun n => variance ((L n)⁻¹ • ∑ i, fittedRemainder b (fun x => q x (p n)) (a n) ∘ Z n i) P)
      atTop (𝓝 0) := by
  intro L a
  let g := fun n => fittedRemainder b (fun x => q x (p n)) (a n)
  have hg (n) : Measurable (g n) := measurable_fittedRemainder _ hb (hq n)
  have hgb (n) (z : X × ℝ) : |g n z| ≤ B := (crossingRemainder_bound _ _).trans (hbB z.1)
  have hL : Tendsto L atTop atTop := by
    simp only [L,Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hN
  obtain ⟨C,hC,events⟩ := D.fitted_crossing_support μ κ cut hlo bound T p hp hN b hB hbB hq hm
  have hP := (tendsto_nhdsWithin_iff.mp hp).2
  have hv : ∀ᶠ n in atTop, variance ((L n)⁻¹ • ∑ i, g n ∘ Z n i) P ≤ (B^2 * C)/(L n) := by
    filter_upwards [events,hL.eventually_gt_atTop 0,hP,hN.eventually_gt_atTop 0] with n ev hLn hpn hNN
    obtain ⟨A,hA,hpr,hzero⟩ := ev
    change 0 < p n at hpn
    have hT : 0 < T n := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h] at hNN
    apply (independent_remainder_variance_le (p := C*p n/L n) P hT hpn (fun i => g n ∘ Z n i)
      (fun i => MemLp.of_bound ((hg n).comp (hZ n i)).aestronglyMeasurable B (ae_of_all _ fun w => hgb n _))
      (fun _ _ hij => ((hiZ n).indepFun hij).comp (hg n) (hg n))
      (fun i => Z n i ⁻¹' A) (fun i => (hZ n i) hA)
      (fun i => ae_of_all _ fun w => ⟨hgb n _,hzero _⟩)
      (fun i => by rw [← map_measureReal_apply (hZ n i) hA, law n i]; exact hpr)).trans
    exact le_of_eq (by field_simp [hpn.ne',hLn.ne']; ring)
  apply squeeze_zero' (Eventually.of_forall fun _ => variance_nonneg _ _) hv
  exact tendsto_const_nhds.div_atTop hL

end ExtremalQR.Curvature
