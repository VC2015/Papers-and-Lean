import ExtremalQR.RegressionNormalization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Set Filter
namespace ExtremalQR.Extreme
noncomputable section
theorem regression_design_mean {D E : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (X : D → E →L[ℝ] ℝ) (cX : Continuous X) :
    ∃ m : E →L[ℝ] ℝ, ∀ z, m z = ∫ y, X y.2 z ∂ν := by
  obtain ⟨H,hH⟩ := (isCompact_range cX.norm).bddAbove
  have integrable : Integrable (fun y : ℝ × D => X y.2) ν := (integrable_const H).mono'
    (cX.measurable.comp measurable_snd).aestronglyMeasurable
    (.of_forall fun y => hH (mem_range_self y.2))
  exact ⟨_,ContinuousLinearMap.integral_apply integrable⟩
end
end ExtremalQR.Extreme
