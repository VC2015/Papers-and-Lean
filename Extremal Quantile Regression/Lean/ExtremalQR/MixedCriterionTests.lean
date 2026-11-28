import ExtremalQR.MixedCriterionLaw

/-! The open-set formulation of the mixed finite-dimensional criterion law,
with the limit evaluated directly on its marked-arrival probability space. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction
namespace ExtremalQR.Extreme

theorem mixed_open_tests {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {m : ℕ}
    (P : ProbabilityMeasure Ω) (R : ProbabilityMeasure Ω') (I : Finset (Fin m))
    (A X : ℕ → Ω → Fin m → ℝ) (Y : Ω' → Fin m → ℝ) (Q : Ω' → Fin m → EReal)
    (mA : ∀ n, Measurable (A n)) (mX : ∀ n, Measurable (X n)) (mY : AEMeasurable Y R)
    (weak : ∀ f : (Fin m → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (A n w) ∂P.toMeasure) atTop
      (𝓝 (∫ w, f (Y w) ∂ R.toMeasure)))
    (agree : ∀ n w i, i ∈ I → X n w i = A n w i)
    (exterior : ∀ i ∉ I, ∀ b : ℝ, Tendsto (fun n => (P : Measure Ω) {w | X n w i ≤ b}) atTop (𝓝 0))
    (identify : ∀ᵐ w ∂ R.toMeasure, ∀ i, Q w i = if i ∈ I then (Y w i : EReal) else ⊤)
    (U : Set (Fin m → EReal)) (op : IsOpen U) :
    R.toMeasure (Q ⁻¹' U) ≤ liminf (fun n => P.toMeasure {w | (fun i => (X n w i : EReal)) ∈ U}) atTop := by
  classical
  letI := metrizableSpaceMetric EReal
  let f := fun (z : Fin m → ℝ) i => if i ∈ I then (z i : EReal) else ⊤
  have mf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ I
    · simpa [f,hi] using continuous_coe_real_ereal.measurable.comp (measurable_pi_apply i (X := fun _ : Fin m => ℝ))
    · simp [f,hi,measurable_const]
  have mx' n : Measurable (fun w i => (X n w i : EReal)) := measurable_pi_lambda _ fun i =>
    continuous_coe_real_ereal.measurable.comp ((measurable_pi_apply i).comp (mX n))
  have hw : Tendsto (fun n => P.map (mA n).aemeasurable) atTop (𝓝 (R.map mY)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    simpa only [ProbabilityMeasure.toMeasure_map,integral_map (mA _).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map mY g.continuous.aestronglyMeasurable] using weak g
  have bound := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (mixed_criterion_law P I A X mA (R.map mY) hw agree exterior mf mx') op
  simp only [ProbabilityMeasure.map_apply' _ _ op.measurableSet,
    ProbabilityMeasure.map_apply' _ _ (mf op.measurableSet)] at bound
  change (R.map mY : Measure (Fin m → ℝ)) (f ⁻¹' U) ≤ _ at bound
  rw [ProbabilityMeasure.map_apply' _ _ (mf op.measurableSet)] at bound
  refine le_trans (le_of_eq (measure_congr ?_)) bound
  filter_upwards [identify] with w hw
  exact congrArg (fun a => a ∈ U) (show Q w = f (Y w) from funext hw)
end ExtremalQR.Extreme
