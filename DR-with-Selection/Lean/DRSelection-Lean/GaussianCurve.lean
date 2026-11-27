import GaussianBridge
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian

/-- The probability of a lower orthant under the Gaussian construction, defined
also at perfect positive and negative correlation. -/
def curve (m c r : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (lowerOrthant m c r)

theorem curve_eq_phi2 (m c r : ℝ) (hr : |r| < 1) : curve m c r = Phi2 m c r :=
  (phi2_eq_product_probability m c r hr).symm

private abbrev γ := gaussianReal 0 1
private instance : NoAtoms γ :=
  ⟨fun x => gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (measure_singleton x)⟩

private theorem lower_meas (m c r : ℝ) : MeasurableSet (lowerOrthant m c r) :=
  (measurableSet_le measurable_fst measurable_const).inter
   (measurableSet_le ((measurable_const.mul measurable_fst).add
    (measurable_const.mul measurable_snd)) measurable_const)

private theorem ae_ne_const (t : ℝ) : ∀ᵐ x ∂γ, x ≠ t :=
  ae_iff.mpr (by simp)

private theorem ae_no_boundary (m r : ℝ) : ∀ᵐ p : ℝ × ℝ ∂γ.prod γ,
    r*p.1 + Real.sqrt (1-r^2)*p.2 ≠ m := by
  apply Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    measurable_const).compl) |>.mpr
  by_cases hs : Real.sqrt (1-r^2) = 0
  · have hr : r ≠ 0 := by rintro rfl; norm_num at hs
    filter_upwards [ae_ne_const (m/r)] with x hx
    filter_upwards with y
    simp only [hs, zero_mul, add_zero]
    intro h
    apply hx
    apply (eq_div_iff hr).mpr
    linarith
  · filter_upwards with x
    filter_upwards [ae_ne_const ((m-r*x)/Real.sqrt (1-r^2))] with y hy
    intro h
    exact hy ((eq_div_iff hs).mpr (by linarith))

theorem curve_continuous (m c : ℝ) : Continuous (curve m c) := by
  let F := fun (r : ℝ) => (lowerOrthant m c r).indicator (fun _ : ℝ × ℝ => (1:ℝ))
  have repr (r : ℝ) : curve m c r = ∫ p, F r p ∂γ.prod γ :=
    (integral_indicator_one (μ := γ.prod γ) (lower_meas m c r)).symm
  rw [show curve m c = fun r => ∫ p, F r p ∂γ.prod γ from funext repr, continuous_iff_continuousAt]
  intro r
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact .of_forall fun t => (measurable_const.indicator (lower_meas m c t)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    filter_upwards with p
    simp only [F,Set.indicator]
    split <;> norm_num
  · exact integrable_const _
  · filter_upwards [ae_no_boundary m r] with p hp
    have hh : Continuous (fun s : ℝ => s*p.1 + Real.sqrt (1 - s^2)*p.2) := by fun_prop
    by_cases hc : p.1 ≤ c
    · rcases lt_or_gt_of_ne hp with hlo|hhi
      · apply tendsto_const_nhds.congr'
        filter_upwards [hh.continuousAt.eventually_lt continuousAt_const hlo] with s hs
        simp [F,lowerOrthant,hc,hs.le,hlo.le]
      · apply tendsto_const_nhds.congr'
        filter_upwards [continuousAt_const.eventually_lt hh.continuousAt hhi] with s hs
        simp [F,lowerOrthant,hc,not_le.mpr hhi,not_le.mpr hs]
    · apply tendsto_const_nhds.congr'
      exact .of_forall fun s => by simp [F,lowerOrthant,hc]

theorem curve_one (m c : ℝ) : curve m c 1 = min (Phi m) (Phi c) := by
  have seteq : lowerOrthant m c 1 = Iic (min m c) ×ˢ univ := by
    ext ⟨x,y⟩
    simp [lowerOrthant, le_min_iff, and_comm]
  rw [curve, seteq, measureReal_prod_prod]
  rw [show γ.real univ = 1 by simp [measureReal_def], mul_one,← phi_eq_gaussian_probability]
  exact phi_strictMono.monotone.map_min

end DRSelection.Gaussian

namespace DRSelection.Gaussian
private theorem normal_neg_invariant :
    Measure.map (fun x : ℝ => -x) γ = γ := by
  simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))

theorem phi_neg (m : ℝ) : Phi (-m) = 1 - Phi m := by
  have sym : γ (Iic (-m)) = γ (Ici m) := by
    conv_lhs => rw [← normal_neg_invariant]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    change (-x ≤ -m) ↔ _
    simp
  rw [phi_eq_gaussian_probability, phi_eq_gaussian_probability, measureReal_def, sym]
  change γ.real (Ici m) = 1 - γ.real (Iic m)
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := γ) (a := m)), ← compl_Iic,
    measureReal_compl measurableSet_Iic]
  simp [measureReal_def]

theorem curve_neg_one (m c : ℝ) : curve m c (-1) = max 0 (Phi m + Phi c - 1) := by
  have seteq : lowerOrthant m c (-1) = Icc (-m) c ×ˢ univ := by
    ext ⟨x,y⟩
    simpa [lowerOrthant, and_comm] using
      (show (x ≤ c ∧ -x ≤ m) ↔ -m ≤ x ∧ x ≤ c by constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith)
  rw [curve, seteq, measureReal_prod_prod, show γ.real univ = 1 by simp [measureReal_def],mul_one]
  by_cases h : -m ≤ c
  · rw [← Iic_diff_Iio, measureReal_diff (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr h))
      measurableSet_Iio, measureReal_congr (Iio_ae_eq_Iic (μ := γ) (a := -m)),
      ← phi_eq_gaussian_probability, ← phi_eq_gaussian_probability, phi_neg]
    have hle := phi_strictMono.monotone h
    rw [phi_neg] at hle
    rw [max_eq_right (by linarith)]
    ring
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h), measureReal_empty]
    have hle := phi_strictMono (lt_of_not_ge h)
    rw [phi_neg] at hle
    rw [max_eq_left (by linarith)]

theorem phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top γ univ)).comp (tendsto_measure_Iic_atTop γ)
  rw [show Phi = (fun t => γ.real (Iic t)) from funext phi_eq_gaussian_probability]
  simpa [Function.comp_def, measureReal_def] using h

theorem phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  have h := phi_atTop.comp tendsto_neg_atBot_atTop
  have h' := tendsto_const_nhds (x := (1:ℝ)) |>.sub h
  simpa only [Function.comp_def, phi_neg, sub_sub_cancel, sub_self] using h'

/-- Every interior marginal probability has a finite, unique standard normal score. -/
theorem normal_score_exists {u : ℝ} (hu : u ∈ Ioo 0 1) : ∃! m : ℝ, Phi m = u := by
  obtain ⟨a,ha⟩ := (phi_atBot.eventually_lt_const hu.1).exists
  obtain ⟨b,hb⟩ := (phi_atTop.eventually_const_lt hu.2).exists
  obtain ⟨m,hm⟩ := intermediate_value_univ a b phi_continuous ⟨ha.le,hb.le⟩
  exact ⟨m,hm,fun y hy => phi_strictMono.injective (hy.trans hm.symm)⟩

end DRSelection.Gaussian
