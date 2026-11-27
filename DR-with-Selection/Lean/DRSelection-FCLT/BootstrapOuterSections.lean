import CondBLTransfer
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Conditioning an outer probability estimate on the data requires care
when the multiplier-process distance is a nonmeasurable supremum. A
measurable hull on the product space controls every multiplier section
and gives the conditional tail estimate by Markov's inequality. -/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace DRSelection.Bootstrap

theorem conditional_outer_tail_bound {D V : Type*} [MeasurableSpace D] [MeasurableSpace V]
    (P : Measure D) [IsProbabilityMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (B : Set (D × V)) {κ : ℝ} (hκ : 0 < κ) :
    P.real {d | κ < Q.real (Prod.mk d ⁻¹' B)} ≤ (P.prod Q).real B / κ := by
  let H := toMeasurable (P.prod Q) B
  have hm : MeasurableSet H := measurableSet_toMeasurable _ _
  have sub : B ⊆ H := subset_toMeasurable _ _
  have hsub : {d | κ < Q.real (Prod.mk d ⁻¹' B)} ⊆
      {d | ENNReal.ofReal κ ≤ Q (Prod.mk d ⁻¹' H)} := by
    intro d hd
    apply le_trans _ (measure_mono (preimage_mono sub))
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (le_of_lt hd)
  have h := (mul_le_mul_left' (measure_mono (μ := P) hsub) (ENNReal.ofReal κ)).trans
    (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hm) _)
  rw [← Measure.prod_apply hm, show (P.prod Q) H = (P.prod Q) B from measure_toMeasurable B] at h
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ.le] at hreal
  exact (le_div_iff₀ hκ).2 ((mul_comm _ _).trans_le hreal)

/-- Joint outer-probability negligibility implies conditional negligibility
in outer data probability for independent multiplier draws. -/
theorem conditional_vanishes_of_joint
    {D V : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (V n)]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (a : (n : ℕ) → D n → V n → ℝ)
    (joint : VanishesInOuterProbability (fun n => (P n).prod (Q n))
      (fun n p => a n p.1 p.2)) (δ : ℝ) (hδ : 0 < δ) :
    VanishesInOuterProbability P (fun n d => (Q n).real {v | δ < a n d v}) := by
  intro κ hκ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => ((P n).prod (Q n)).real {p | δ < a n p.1 p.2} / κ) atTop (𝓝 0)
      from by simpa only [zero_div] using (joint δ hδ).div_const κ)
  · exact fun _ => measureReal_nonneg
  · exact fun n => conditional_outer_tail_bound (P n) (Q n) {p | δ < a n p.1 p.2} hκ

end DRSelection.Bootstrap
