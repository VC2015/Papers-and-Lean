import GaussianMultiplier
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The weak-law topology turns convergence of the conditional variance of a
Gaussian multiplier contrast into weak convergence of that contrast. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.Inference

noncomputable def gaussianContrastLaw (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩

/-- This includes a singular limit variance. It follows by coupling all contrasts
with one standard normal draw and testing against bounded continuous functions. -/
theorem continuous_gaussianContrastLaw : Continuous gaussianContrastLaw := by
  rw [continuous_iff_continuousAt]
  intro v
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  have he (s : ℝ≥0) : (∫ x, f x ∂(gaussianContrastLaw s : Measure ℝ)) =
      ∫ x, f (Real.sqrt (s:ℝ)*x) ∂gaussianReal 0 1 := by
    have hs : (⟨Real.sqrt (s : ℝ)^2, sq_nonneg _⟩ : ℝ≥0) = s :=
      Subtype.ext (Real.sq_sqrt s.2)
    have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (s:ℝ))
    rw [hs,mul_one,mul_zero] at hmap
    change (∫ x, f x ∂gaussianReal 0 s) = _
    rw [← hmap]
    exact integral_map (show Measurable (fun x : ℝ => Real.sqrt (s:ℝ) * x) by fun_prop).aemeasurable f.continuous.aestronglyMeasurable
  simp only [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact .of_forall fun s => (f.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact .of_forall fun s => .of_forall fun x => f.norm_coe_le_norm _
  · exact integrable_const _
  · filter_upwards with x
    exact f.continuous.continuousAt.tendsto.comp <| ((Real.continuous_sqrt.comp NNReal.continuous_coe).mul continuous_const).continuousAt.tendsto

end DRSelection.Inference
