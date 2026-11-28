import ExtremalQR.RegressionUnionVoid

/-! Extending the scalar void estimates of Lemma 9.4 does not require
extending mixing coefficients to new events. The cost of replacing a
tested set is bounded by the expected number of changed hits. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology symmDiff
namespace ExtremalQR.PointProcess

theorem void_from_continuity_class {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E)
    (Z : ℕ → Ω → E) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (B : ℕ → Set E) (mB : ∀ n, MeasurableSet (B n))
    (C : ℕ → ℕ → Set E) (mC : ∀ j n, MeasurableSet (C j n))
    (mass : ℕ → ℝ) (I : ℝ) (rate : Tendsto mass atTop (𝓝 I))
    (void : ∀ j, Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' C j n) 0 n))
      atTop (𝓝 (Real.exp (-(mass j)))))
    (approx : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*ν.real (B n ∆ C j n) ≤ ε) :
    Tendsto (fun n => P.real (chunkVoid (fun i => Z i ⁻¹' B n) 0 n)) atTop (𝓝 (Real.exp (-I))) := by
  have limit := Real.continuous_exp.continuousAt.tendsto.comp rate.neg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨j,close,near⟩ := ((approx (ε/3) h3).and (Metric.tendsto_nhds.mp limit _ h3)).exists
  filter_upwards [close,Metric.tendsto_nhds.mp (void j) _ h3] with n nn hn
  have hit (i) : P.real ((Z i ⁻¹' B n) ∆ (Z i ⁻¹' C j n)) = ν.real (B n ∆ C j n) :=
    congrArg ENNReal.toReal ((marg i).measure_preimage (((mB n).symmDiff (mC j n)).nullMeasurableSet))
  have err := row_interpolation_error P _ _ (fun i => (marg i).measurable (mB n))
    (fun i => (marg i).measurable (mC j n)) n n le_rfl
  simp only [Nat.sub_self,Finset.range_zero,Finset.sum_empty,add_zero,hit,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at err
  have tri := dist_triangle4 (P.real (chunkVoid (fun i => Z i ⁻¹' B n) 0 n))
    (P.real (chunkVoid (fun i => Z i ⁻¹' C j n) 0 n)) (Real.exp (-(mass j))) (Real.exp (-I))
  change dist (Real.exp (-(mass j))) (Real.exp (-I)) < ε/3 at near
  simp only [Real.dist_eq] at hn near tri ⊢
  linarith only [err,nn,hn,near,tri]

end ExtremalQR.PointProcess
