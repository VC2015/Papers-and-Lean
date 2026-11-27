import HadamardBootstrap
import HJPortmanteau

open Set Filter MeasureTheory DRSelection.Bootstrap
open scoped Topology
noncomputable section
namespace DRSelection.HadamardDelta

/-- The clipped distance to a closed set is an admissible bounded Lipschitz
test. Its expectation bounds the probability of missing a fixed neighborhood
even when the reference law is singular. -/
theorem bl_neighborhood_bound {W E : Type*} [MeasurableSpace W] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (Q : Measure W) [IsProbabilityMeasure Q]
    (X : W → E) (mX : AEMeasurable X Q) (ν : Measure E) [IsProbabilityMeasure ν]
    {K : Set E} (hK : IsClosed K) {r : ℝ} (hr : 0 < r) :
    (min r 1)*Q.real {w | X w ∉ Metric.thickening r K} ≤
      (min r 1)*ν.real Kᶜ + lawGap Q X ν := by
  let c := min r 1
  have hc : 0 < c := lt_min hr zero_lt_one
  let test : BLTest E := {
    test := fun x => min (Metric.infDist x K) c
    bound := fun x => by rw [abs_of_nonneg (le_min Metric.infDist_nonneg hc.le)]; exact (min_le_right _ _).trans (min_le_right _ _)
    lip := (Metric.lipschitz_infDist_pt K).min_const c }
  have hn (x : E) : 0 ≤ test.test x := le_min Metric.infDist_nonneg hc.le
  have cap (x : E) : test.test x ≤ c := min_le_right _ _
  have gap := test_gap_le (Q:=Q) (X:=X) (L:=ν) test
  rcases K.eq_empty_or_nonempty with rfl|ne
  · have pos : 0 ≤ lawGap Q X ν := (abs_nonneg _).trans gap
    simpa [Metric.thickening_empty] using add_le_add_left pos (min r 1)
  have mtest := test.lip.continuous.measurable
  have iq : Integrable (fun w => test.test (X w)) Q := (integrable_const (1:ℝ)).mono'
    (mtest.comp_aemeasurable mX).aestronglyMeasurable (ae_of_all _ fun w => test.bound (X w))
  have upper : (∫ x, test.test x ∂ν) ≤ c*ν.real Kᶜ := by
    have h := integral_mono_of_nonneg (μ := ν) (ae_of_all ν hn) ((integrable_const c).indicator hK.measurableSet.compl)
      (ae_of_all _ fun x => show test.test x ≤ Kᶜ.indicator (fun _ => c) x by
        by_cases hx : x ∈ K
        · rw [indicator_of_not_mem (show x ∉ Kᶜ from fun h => h hx)]
          change min (Metric.infDist x K) c ≤ 0
          exact (min_le_left _ _).trans (Metric.infDist_zero_of_mem hx).le
        · rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
          exact cap x)
    simpa [integral_indicator_const c hK.measurableSet.compl,smul_eq_mul,mul_comm] using h
  have sub : {w | X w ∉ Metric.thickening r K} ⊆ {w | c ≤ test.test (X w)} := by
    intro w hw
    have h := le_of_not_gt (fun hh => hw ((Metric.mem_thickening_iff_infDist_lt ne).2 hh))
    exact le_min ((min_le_left r 1).trans h) le_rfl
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all Q (fun w => hn (X w))) iq c
  have lb := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=Q) sub) hc.le).trans mark
  have ub := le_abs_self ((∫ w, test.test (X w) ∂Q) - ∫ x, test.test x ∂ν)
  change c*_ ≤ c*_+_
  linarith

end DRSelection.HadamardDelta
