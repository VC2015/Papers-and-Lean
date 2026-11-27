import GaussianIdentification

/-! Correlation order from single crossing of the conditional Gaussian CDFs.
A larger correlation makes the conditional probit index steeper in the
negative direction. To the left of the crossing, compare the lower-tail
integrals directly. To its right, compare complementary integrals and use
equality of the untruncated outcome probabilities. -/
open MeasureTheory Set ProbabilityTheory

noncomputable section
namespace DRSelection.Gaussian

private theorem scaled_slope_strict {r R : ℝ} (hr : |r| < 1) (hR : |R| < 1) (hlt : r < R) :
    r / Real.sqrt (1-r^2) < R / Real.sqrt (1-R^2) := by
  have pos {x : ℝ} (hx : |x| < 1) : 0 < Real.sqrt (1-x^2) := by
    apply Real.sqrt_pos.2
    obtain ⟨lo, hi⟩ := abs_lt.mp hx
    nlinarith [mul_pos (sub_pos.mpr hi) (by linarith : 0 < 1+x)]
  have sp := pos hr
  have Sp := pos hR
  apply (div_lt_div_iff₀ sp Sp).2
  have ident : (r * Real.sqrt (1-R^2))^2 - (R * Real.sqrt (1-r^2))^2 = r^2 - R^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_pos.mp sp).le, Real.sq_sqrt (Real.sqrt_pos.mp Sp).le]
    ring
  by_cases hrpos : 0 ≤ r
  · have hRpos := hrpos.trans_lt hlt
    have hsq : r^2 < R^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < R+r)]
    have aux : (r * Real.sqrt (1-R^2))^2 < (R * Real.sqrt (1-r^2))^2 := by linarith
    exact (sq_lt_sq₀ (mul_nonneg hrpos Sp.le) (mul_nonneg hRpos.le sp.le)).mp aux
  · by_cases hRpos : 0 ≤ R
    · exact (mul_neg_of_neg_of_pos (lt_of_not_ge hrpos) Sp).trans_le (mul_nonneg hRpos sp.le)
    · have hsq : R^2 < r^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < -R-r)]
      have aux : (-(R * Real.sqrt (1-r^2)))^2 < (-(r * Real.sqrt (1-R^2)))^2 := by
        simp only [neg_sq]
        linarith
      exact neg_lt_neg_iff.mp <| (sq_lt_sq₀ (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hRpos) sp.le)) (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hrpos) Sp.le))).mp aux

private theorem strict_integral {μ : Measure ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hs : MeasurableSet s) (hmass : 0 < μ s)
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ v ∈ s, f v < g v) :
    ∫ v in s, f v ∂μ < ∫ v in s, g v ∂μ := by
  have nonneg : 0 ≤ᵐ[μ.restrict s] fun x => g x - f x :=
    (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx => (sub_pos.mpr (h x hx)).le)
  have supp : s ⊆ Function.support (fun x => g x - f x) ∩ s :=
    fun x hx => ⟨ne_of_gt (sub_pos.mpr (h x hx)), hx⟩
  have pos := (setIntegral_pos_iff_support_of_nonneg_ae nonneg
    (hg.integrableOn.sub hf.integrableOn)).2 (hmass.trans_le (measure_mono supp))
  simpa only [integral_sub hg.integrableOn hf.integrableOn, sub_pos] using pos

/-- At fixed outcome score, constancy of the unconditional Gaussian marginal
and the sign of the probit slopes imply strict correlation ordering at every cut. -/
theorem phi2_strictMonoOn_of_marginal (m c : ℝ)
    (marginal : ∀ r : ℝ, |r| < 1 →
      (∫ v, Phi (m / Real.sqrt (1-r^2) + (-r / Real.sqrt (1-r^2))*v) ∂gaussianReal 0 1) = Phi m) :
    StrictMonoOn (Phi2 m c) (Ioo (-1 : ℝ) 1) := by
  intro r hr R hR hlt
  have hr' := abs_lt.mpr hr
  have hR' := abs_lt.mpr hR
  let a := fun t : ℝ => m / Real.sqrt (1-t^2)
  let b := fun t : ℝ => -t / Real.sqrt (1-t^2)
  let g := fun t v : ℝ => Phi (a t+b t*v)
  let γ := gaussianReal 0 1
  have h_b : b R < b r := by
    dsimp [b]
    simpa only [neg_div] using neg_lt_neg (scaled_slope_strict hr' hR' hlt)
  have integ (t : ℝ) : Integrable (g t) γ := by
    apply (integrable_const (μ := γ) (1:ℝ)).mono'
    · exact (phi_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (phi_mem_unit _).1]
        exact (phi_mem_unit _).2
  have ac := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero
  letI : NoAtoms γ :=
    ⟨fun x => gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (measure_singleton x)⟩
  change (∫ v in Iic c, g r v ∂γ) < ∫ v in Iic c, g R v ∂γ
  by_cases hc : a r + b r*c ≤ a R + b R*c
  · rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    refine strict_integral measurableSet_Iio ?_ (integ r) (integ R) ?_
    · exact pos_iff_ne_zero.mpr fun h => by simpa [Real.volume_Iio] using ac h
    · intro v hv
      apply phi_strictMono
      nlinarith [mul_pos (sub_pos.mpr h_b) (sub_pos.mpr hv)]
  · have right : (∫ v in Ioi c, g R v ∂γ) < ∫ v in Ioi c, g r v ∂γ := by
      refine strict_integral measurableSet_Ioi ?_ (integ R) (integ r) ?_
      · exact pos_iff_ne_zero.mpr fun h => by simpa [Real.volume_Ioi] using ac h
      · intro v hv
        apply phi_strictMono
        nlinarith [mul_pos (sub_pos.mpr h_b) (sub_pos.mpr hv)]
    have split (t : ℝ) (ht : |t| < 1) :
        (∫ v in Iic c, g t v ∂γ) + (∫ v in Ioi c, g t v ∂γ) = Phi m := by
      rw [← compl_Iic, integral_add_compl measurableSet_Iic (integ t)]
      exact marginal t ht
    linarith [split r hr', split R hR']

end DRSelection.Gaussian
