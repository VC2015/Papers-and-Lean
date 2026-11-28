import ExtremalQR.IntermediateSampling
import ExtremalQR.RegressionDrift
import ExtremalQR.ConvexUniform

/-! The drift of the observed regression criterion is the normalized sum of
Knight remainders. Its mean and variance give pointwise convergence in probability.
Convexity then gives the local uniform approximation needed to compare minimizers. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature
open ExtremalQR.Inversion ExtremalQR.Intermediate

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}

/-- Rows of design-response pairs with the selected sampling clause and common marginal law. The
response quantiles are specified by cuts of the conditional CDF on the tail. -/
structure IntermediateSample (P : Measure Ω) (μ : Measure X) (κ : Kernel X ℝ)
    (Q : ℝ → ℝ) (q : X → ℝ → ℝ) (K : X → ℝ) (ξ : ℝ) (mode : IntermediateSamplingMode := .iid) where
  T : ℕ → ℕ
  p : ℕ → ℝ
  Z : ∀ n, Fin (T n) → Ω → X × ℝ
  measurable : ∀ n i, Measurable (Z n i)
  /-- Sampling evidence, definitionally row independence for the default i.i.d. model. -/
  indep : IntermediateSampling mode P μ κ Q K p T Z
  law : ∀ n i, P.map (Z n i) = μ ⊗ₘ κ
  small : Tendsto p atTop (𝓝[>] (0:ℝ))
  count : Tendsto (fun n => p n*(T n : ℝ)) atTop atTop
  densities : QuantileDensities Q q K ξ
  cuts : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) u (q x u)
  compactK : ∃ lo hi : ℝ, 0 < lo ∧ ∀ x, K x ∈ Icc lo hi
  measurable_q : ∀ n, Measurable (fun x => q x (p n))

namespace IntermediateSample
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P μ κ Q q K ξ mode)

noncomputable def rootCount (n : ℕ) := Real.sqrt (S.p n*S.T n)
noncomputable def scale (m : ℝ) (n : ℕ) := S.rootCount n/(Q (m*S.p n)-Q (S.p n))
noncomputable def drift (m : ℝ) (b : X → ℝ) (n : ℕ) : Ω → ℝ :=
  (S.rootCount n)⁻¹ • ∑ i, fittedRemainder b (fun x => q x (S.p n)) (S.scale m n) ∘ S.Z n i

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem rootCount_tendsto : Tendsto S.rootCount atTop atTop := by
  change Tendsto (fun n => Real.sqrt (S.p n * (S.T n : ℝ))) atTop atTop
  simp only [Real.sqrt_eq_rpow]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp S.count

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem scale_eventually_pos {m : ℝ} (hm : 1 < m) : ∀ᶠ n in atTop, 0 < S.scale m n := by
  filter_upwards [S.rootCount_tendsto.eventually_gt_atTop 0,S.densities.gap_positive S.small hm]
    with n h g using div_pos h g

theorem variance_drift {m : ℝ} (hm : 1 < m) (b : X → ℝ) (hb : Measurable b)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, |b x| ≤ B) :
    Tendsto (fun n => variance (S.drift m b n) P) atTop (𝓝 0) := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  cases mode with
  | iid =>
    exact S.densities.iid_remainder_variance μ κ S.cuts hlo hK P S.T S.p S.small S.count
      S.Z S.measurable S.indep S.law b hb hB hbB S.measurable_q hm
  | stationary =>
    obtain ⟨z,sz,row,⟨h⟩⟩ := S.indep
    have count : Tendsto (fun n : ℕ => S.p n*n) atTop atTop := by simpa only [sz] using S.count
    have lim := S.densities.stationary_remainder_variance μ κ S.cuts hlo hK P z h.marginal S.p S.small count
      h.M h.γ h.φ h.hM h.gamma_pos h.gamma_lt h.crossing_decay h.rate h.mix b hb hB hbB S.measurable_q hm
    apply lim.congr
    intro n
    have sum (g : ℕ → Ω → ℝ) : (∑ i : Fin (S.T n), g i.val) = ∑ i ∈ Finset.range n, g i :=
      (Fin.sum_univ_eq_sum_range g _).trans (by rw [sz])
    simp only [drift,rootCount,scale,row,sz]
    rw [sum (fun i => fittedRemainder b _ _ ∘ z i)]

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
private theorem memLp_drift {m : ℝ} (b : X → ℝ) (hb : Measurable b)
    {B : ℝ} (hbB : ∀ x, |b x| ≤ B) (n : ℕ) : MemLp (S.drift m b n) 2 P := by
  apply MemLp.const_smul
  apply memLp_finset_sum'
  intro i _
  exact MemLp.of_bound ((measurable_fittedRemainder _ hb (S.measurable_q n)).comp
    (S.measurable n i)).aestronglyMeasurable B
    (ae_of_all _ fun w => (crossingRemainder_bound _ _).trans (hbB (S.Z n i w).1))

theorem mean_drift {m : ℝ} (hm : 1 < m) (b : X → ℝ) (hb : Measurable b)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, |b x| ≤ B) :
    Tendsto (fun n => ∫ w, S.drift m b n w ∂P) atTop (𝓝 (∫ x, (b x)^2/2*(curvature m ξ/(K x)^ξ) ∂μ)) := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  have h := S.densities.population_drift μ κ S.cuts hlo hK S.small S.rootCount_tendsto hm hB b hb hbB S.measurable_q
  apply h.congr'
  filter_upwards [S.rootCount_tendsto.eventually_gt_atTop 0,(tendsto_nhdsWithin_iff.mp S.small).2] with n hL hp
  let g := fittedRemainder b (fun x => q x (S.p n)) (S.scale m n)
  have mg : Measurable g := measurable_fittedRemainder _ hb (S.measurable_q n)
  have hi (i : Fin (S.T n)) : Integrable (g ∘ S.Z n i) P :=
    (integrable_const B).mono' (mg.comp (S.measurable n i)).aestronglyMeasurable
      (ae_of_all _ fun w => (crossingRemainder_bound _ _).trans (hbB (S.Z n i w).1))
  have eq (i : Fin (S.T n)) : (∫ w, g (S.Z n i w) ∂P) = ∫ z, g z ∂(μ ⊗ₘ κ) := by
    rw [← S.law n i,integral_map (S.measurable n i).aemeasurable mg.aestronglyMeasurable]
  simp only [drift,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  change S.rootCount n/S.p n * (∫ z, g z ∂(μ ⊗ₘ κ)) =
    ∫ w, (S.rootCount n)⁻¹ * (∑ i, (g ∘ S.Z n i) w) ∂P
  have hsum := integral_finset_sum (μ := P) (f := fun i w => g (S.Z n i w)) Finset.univ (fun i _ => hi i)
  simp only [integral_const_mul,Function.comp_apply,hsum,eq,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hsq : (S.rootCount n)^2 = S.p n*S.T n := Real.sq_sqrt (mul_nonneg (show 0<S.p n from hp).le (Nat.cast_nonneg _))
  field_simp [hL.ne',ne_of_gt (show 0<S.p n from hp)]
  linear_combination (∫ z, g z ∂(μ ⊗ₘ κ))*hsq

/-- Pointwise convergence in probability for the actual drift, including its design
weight, follows by Chebyshev's inequality. -/
theorem drift_in_probability {m : ℝ} (hm : 1 < m) (b : X → ℝ) (hb : Measurable b)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x, |b x| ≤ B) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => P {w | δ ≤ |S.drift m b n w - ∫ x, (b x)^2/2*(curvature m ξ/(K x)^ξ) ∂μ|})
      atTop (𝓝 0) := by
  let D := ∫ x, (b x)^2/2*(curvature m ξ/(K x)^ξ) ∂μ
  have hm' := S.mean_drift hm b hb hB hbB
  have hv := (S.variance_drift hm b hb hB hbB).div_const ((δ/2)^2)
  have he : Tendsto (fun n => ENNReal.ofReal (variance (S.drift m b n) P / (δ/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => zero_le _)
  filter_upwards [Metric.tendsto_nhds.mp hm' (δ/2) (half_pos hδ)] with n hn
  apply (measure_mono ?_).trans (meas_ge_le_variance_div_sq (S.memLp_drift b hb hbB n) (half_pos hδ))
  intro w hw
  change δ ≤ |S.drift m b n w-D| at hw
  change |(∫ w, S.drift m b n w ∂P)-D| < δ/2 at hn
  have h := abs_sub_le (S.drift m b n w) (∫ w, S.drift m b n w ∂P) D
  change δ/2 ≤ |S.drift m b n w - ∫ w, S.drift m b n w ∂P|
  linarith

end IntermediateSample
end ExtremalQR.Curvature
