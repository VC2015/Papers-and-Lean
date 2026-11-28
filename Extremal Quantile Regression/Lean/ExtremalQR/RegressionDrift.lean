import ExtremalQR.RegressionCrossings

/-! To compute the drift in (9.48), condition on the design and integrate the
conditional CDF across the interval traversed by the residual. Its first-order
increment is linear in the displacement, so its integral is quadratic. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology Interval ENNReal
namespace ExtremalQR.Curvature
open ExtremalQR.Intermediate ExtremalQR.Inversion

/-- The conditional expectation of the observed check-loss remainder is the
integral of the change in the conditional CDF over the fitted displacement. -/
theorem mean_crossingRemainder (ν : Measure ℝ) [IsProbabilityMeasure ν] (b q : ℝ)
    {a : ℝ} (ha : 0 < a) :
    (∫ y, crossingRemainder b (a*(y-q)) ∂ν) =
      ∫ s in (0:ℝ)..b, ν.real (Iic (q+s/a)) - ν.real (Iic q) := by
  let f := fun y s => eventHit (Iic (q+s/a)) y - eventHit (Iic q) y
  have eq (y) : crossingRemainder b (a*(y-q)) = ∫ s in (0:ℝ)..b, f y s := by
    rw [crossingRemainder_eq_integral]
    apply intervalIntegral.integral_congr
    intro s _
    have e : a*(y-q) ≤ s ↔ y ≤ q+s/a := by
      rw [mul_comm,← le_div_iff₀ ha, ← sub_le_iff_le_add']
    have e0 : a*(y-q) ≤ 0 ↔ y ≤ q := by rw [mul_comm, ← le_div_iff₀ ha,zero_div,sub_nonpos]
    simp only [f,eventHit,indicator,mem_Ici,mem_Iic,e,e0]
  have hi (s) : (∫ y, f y s ∂ν) = ν.real (Iic (q+s/a)) - ν.real (Iic q) := by
    unfold f eventHit
    rw [integral_sub (μ := ν) (f := (Iic (q+s/a)).indicator (fun _ => (1:ℝ))) (g := (Iic q).indicator (fun _ => (1:ℝ))) ((integrable_const (1:ℝ)).indicator measurableSet_Iic)
        ((integrable_const (1:ℝ)).indicator measurableSet_Iic)]
    simp [eventHit,integral_indicator_const,smul_eq_mul]
  have hf : Measurable (Function.uncurry f) := by
    let A : Set (ℝ × ℝ) := {z | z.1 ≤ q+z.2/a}
    have hA : MeasurableSet A := measurableSet_le measurable_fst ((measurable_snd.div_const a).const_add q)
    exact (measurable_const.indicator hA).sub (((measurable_const.indicator measurableSet_Iic).comp measurable_fst))
  have swap (l r : ℝ) :
      (∫ y, ∫ s in Ioc l r, f y s ∂volume ∂ν) = ∫ s in Ioc l r, ∫ y, f y s ∂ν := by
    apply integral_integral_swap
    apply (integrable_const (2:ℝ)).mono' hf.aestronglyMeasurable
    apply ae_of_all
    intro z
    simp only [Function.uncurry,f,eventHit,Set.indicator,Real.norm_eq_abs]
    split_ifs <;> norm_num
  simp_rw [eq,← hi]
  rcases le_total 0 b with h | h
  · simp only [intervalIntegral.integral_of_le h,swap]
  · simp only [intervalIntegral.integral_of_ge h,integral_neg,swap]

variable {X : Type*} {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}

/-- Uniform conditional drift for all bounded design displacements. This
calculates the expectation in (9.50) and allows either sign of the displacement. -/
theorem QuantileDensities.conditional_drift (D : QuantileDensities Q q K ξ)
    (κ : X → Measure ℝ) [∀ x, IsProbabilityMeasure (κ x)]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    {p L : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hL : Tendsto L atTop atTop)
    {m B : ℝ} (hm : 1 < m) (hB : 0 ≤ B) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x b, |b| ≤ B →
      |L n / p n * (∫ y, crossingRemainder b
        (L n/(Q (m*p n)-Q (p n))*(y-q x (p n))) ∂κ x) -
        b^2/2*(curvature m ξ/(K x)^ξ)| < ε := by
  intro ε hε
  let δ := ε/(4*(B+1))
  have hBp : 0 < B+1 := by linarith
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hu := D.local_cdf_uniform (fun x y => (κ x).real (Iic y)) cut hlo bound hp hL hm B δ hδ
  filter_upwards [hu,D.gap_positive hp hm,(tendsto_nhdsWithin_iff.mp hp).2,hL.eventually_gt_atTop 0]
    with n hn hg hpn hLn x b hbound
  let a := L n/(Q (m*p n)-Q (p n))
  let c := curvature m ξ/(K x)^ξ
  let F := fun s => (κ x).real (Iic (q x (p n)+s/a))
  have ha : 0 < a := div_pos hLn hg
  have hF : Monotone F := fun s t h => measureReal_mono (Iic_subset_Iic.mpr
      (add_le_add_left (div_le_div_of_nonneg_right h ha.le) _))
  have hFt : IntervalIntegrable (fun s => L n/p n * (F s-F 0)) volume 0 b :=
    (hF.intervalIntegrable.sub intervalIntegrable_const).const_mul _
  have hct : IntervalIntegrable (fun s : ℝ => c*s) volume 0 b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have he (s : ℝ) (hs : |s| ≤ B) : |L n*(F s/p n-1)-s*c| < δ := by
    simpa only [F,a,div_div_eq_mul_div,c,mul_div_assoc] using hn x s hs
  have he₀ := he 0 (by simpa using hB)
  simp only [zero_mul,sub_zero] at he₀
  have hnorm (s : ℝ) (hs : s ∈ Ι (0:ℝ) b) :
      ‖L n/p n * (F s-F 0)-c*s‖ ≤ 2*δ := by
    have hsB : |s| ≤ B := by
      rcases le_total 0 b with hb|hb
      · rw [uIoc_of_le hb] at hs
        rw [abs_of_pos hs.1]
        exact hs.2.trans ((le_abs_self _).trans hbound)
      · rw [uIoc_of_ge hb] at hs
        rw [abs_of_nonpos hs.2]
        exact (neg_le_neg hs.1.le).trans ((neg_le_abs b).trans hbound)
    have hs' := abs_lt.mp (he s hsB)
    have h0' := abs_lt.mp he₀
    rw [Real.norm_eq_abs,abs_le]
    rw [show L n / p n * (F s-F 0) - c*s =
      (L n*(F s/p n-1)-s*c) - L n*(F 0/p n-1) by ring]
    constructor <;> linarith only [hs'.1,hs'.2,h0'.1,h0'.2]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  have hterm : (∫ s in (0:ℝ)..b, c*s) = b^2/2*c := by
    rw [intervalIntegral.integral_const_mul,integral_id]; ring
  have hF0 : F 0 = (κ x).real (Iic (q x (p n))) := by simp [F]
  rw [intervalIntegral.integral_sub hFt hct,intervalIntegral.integral_const_mul,hterm,
    Real.norm_eq_abs,sub_zero] at hint
  rw [mean_crossingRemainder (κ x) _ _ ha]
  change |L n/p n * (∫ s in (0:ℝ)..b, F s - _) - b^2/2*c| < ε
  rw [← hF0]
  apply hint.trans_lt
  calc
    2*δ*|b| ≤ 2*δ*B := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ < ε := by
      rw [show 2*δ*B = (2*ε*B)/(4*(B+1)) by dsimp [δ]; ring, div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le hB]


/-- The conditional drift integrates to the quadratic population form in (9.48).
Taking `b x = x'z` recovers its design weighting `1/H(x)`. -/
theorem QuantileDensities.population_drift [MeasurableSpace X] (D : QuantileDensities Q q K ξ)
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X ℝ) [IsMarkovKernel κ]
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u))
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    {p L : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hL : Tendsto L atTop atTop)
    {m B : ℝ} (hm : 1 < m) (hB : 0 ≤ B) (b : X → ℝ) (hb : Measurable b) (hbB : ∀ x, |b x| ≤ B)
    (hq : ∀ n, Measurable (fun x => q x (p n))) :
    Tendsto (fun n => L n / p n * ∫ z, fittedRemainder b (fun x => q x (p n))
      (L n/(Q (m*p n)-Q (p n))) z ∂(μ ⊗ₘ κ)) atTop (𝓝 (∫ x, (b x)^2/2*(curvature m ξ/(K x)^ξ) ∂μ)) := by
  let g := fun n => fittedRemainder b (fun x => q x (p n)) (L n/(Q (m*p n)-Q (p n)))
  let f := fun n x => L n/p n * ∫ y, g n (x,y) ∂κ x
  let H := fun x => (b x)^2/2*(curvature m ξ/(K x)^ξ)
  have mg (n) : Measurable (g n) := measurable_fittedRemainder _ hb (hq n)
  have gb (n) (z : X × ℝ) : |g n z| ≤ B := (crossingRemainder_bound _ _).trans (hbB z.1)
  have ig (n) : Integrable (g n) (μ ⊗ₘ κ) := (integrable_const B).mono' (mg n).aestronglyMeasurable
    (ae_of_all _ (gb n))
  have mf (n) : StronglyMeasurable (f n) :=
    ((mg n).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).const_mul _
  have ifn (n) : Integrable (f n) μ := by
    apply (integrable_const (|L n/p n| * B)).mono' (mf n).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,show f n x = _ from rfl,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa using norm_integral_le_of_norm_le_const (f := fun y => g n (x,y)) (μ := κ x) (ae_of_all _ fun y => gb n (x,y))
  have unif ε (hε : 0<ε) : ∀ᶠ n in atTop, ∀ x, |f n x-H x| < ε :=
    (D.conditional_drift (fun x => κ x) cut hlo bound hp hL hm hB ε hε).mono fun _ h x => h x _ (hbB x)
  have hf (x) : Tendsto (fun n => f n x) atTop (𝓝 (H x)) :=
    Metric.tendsto_nhds.mpr fun ε hε => (unif ε hε).mono fun _ h => h x
  obtain ⟨j,hj⟩ := (unif 1 zero_lt_one).exists
  have ih : Integrable H μ := by
    apply ((ifn j).norm.add (integrable_const (1:ℝ))).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (mf n).aestronglyMeasurable) (ae_of_all _ hf))
    refine ae_of_all _ fun x => ?_
    have h := abs_sub (f j x) (f j x-H x)
    simp [Real.norm_eq_abs] at h ⊢
    linarith [hj x]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [unif (ε/2) (half_pos hε)] with n hn
  rw [Measure.integral_compProd (ig n),← integral_const_mul]
  change dist (∫ x, f n x ∂μ) (∫ x, H x ∂μ) < ε
  rw [Real.dist_eq,←integral_sub (ifn n) ih]
  have hh := norm_integral_le_of_norm_le_const (f := fun x => f n x-H x) (C := ε/2) (μ := μ) (ae_of_all _ fun x => (hn x).le)
  simpa only [measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] using
    hh.trans_lt (by simpa using half_lt_self hε)

end ExtremalQR.Curvature
