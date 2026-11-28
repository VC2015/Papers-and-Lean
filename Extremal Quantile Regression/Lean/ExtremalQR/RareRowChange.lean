import ExtremalQR.RegressionPointWeak
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology BoundedContinuousFunction ENNReal
namespace ExtremalQR.PointProcess
noncomputable section
/-- Removing a set of sample rows with vanishing probability preserves the
weak law. The state space can be the full space of point measures. -/
theorem weak_limit_off_rare_rows {E Ω Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω')
    {X U : ℕ → Ω → E} {Y : Ω' → E} (lim : Extreme.WeakLimit P Q X Y) (mu : ∀ n, Measurable (U n))
    (B : ℕ → Set Ω) (rare : Tendsto (fun n => P.toMeasure.real (B n)) atTop (𝓝 0))
    (same : ∀ n w, w ∉ B n → U n w = X n w) : Extreme.WeakLimit P Q U Y := by
  obtain ⟨mx,my,h⟩ := lim
  refine ⟨fun n => (mu n).aemeasurable,my,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_⟩
  intro f
  let u n := ∫ w, f (U n w) ∂ P
  let x n := ∫ w, f (X n w) ∂ P
  have a n : (∫ v, f v ∂(P.map (mx n))) = x n := integral_map (mx n) f.continuous.aestronglyMeasurable
  have b n : (∫ v, f v ∂(P.map (mu n).aemeasurable)) = u n := integral_map (mu n).aemeasurable f.continuous.aestronglyMeasurable
  have weak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  simp only [a] at weak
  have bound (n) : ‖u n - x n‖ ≤ (2*‖f‖)*P.toMeasure.real (B n) := by
    have ix : Integrable (fun w => f (X n w)) P.toMeasure := (integrable_const (μ := P.toMeasure) ‖f‖).mono' (f.continuous.measurable.comp_aemeasurable (mx n)).aestronglyMeasurable
      (ae_of_all _ fun w => f.norm_coe_le_norm (X n w))
    have iu : Integrable (fun w => f (U n w)) P.toMeasure := (integrable_const (μ := P.toMeasure) ‖f‖).mono' (f.continuous.measurable.comp (mu n)).aestronglyMeasurable
      (ae_of_all _ fun w => f.norm_coe_le_norm (U n w))
    change ‖(∫ w, f (U n w) ∂ P)-(∫ w, f (X n w) ∂ P)‖ ≤ _
    rw [← integral_sub iu ix,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B n) (fun w hw => by rw [same n w hw,sub_self])]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun w _ =>
      (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (U n w),f.norm_coe_le_norm (X n w)]))
  have d : Tendsto (fun n => u n-x n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) bound (by simpa using rare.const_mul (2*‖f‖))
  simp only [b]
  simpa using d.add weak
end
end ExtremalQR.PointProcess
