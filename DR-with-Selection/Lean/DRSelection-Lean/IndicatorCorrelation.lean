import GaussianRepresentation

open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace DRSelection.Gaussian

/-- At zero correlation the two Gaussian threshold events are independent. -/
theorem curve_zero (m c : ℝ) : curve m c 0 = Phi m * Phi c := by
  have h : lowerOrthant m c 0 = Iic c ×ˢ Iic m := by
    ext ⟨x,y⟩
    simp [lowerOrthant]
  rw [curve, h, measureReal_prod_prod, ← phi_eq_gaussian_probability, ← phi_eq_gaussian_probability, mul_comm]

/-- Covariance of event indicators, written as the expectation of their centered product. -/
theorem event_indicator_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ ω, (A.indicator (1 : Ω → ℝ) ω - P.real A) *
      (B.indicator (1 : Ω → ℝ) ω - P.real B) ∂P) =
      P.real (A ∩ B) - P.real A * P.real B := by
  let I := fun (S : Set Ω) => S.indicator (1 : Ω → ℝ)
  have hi {S : Set Ω} (h : MeasurableSet S) : Integrable (I S) P :=
    (integrable_const 1).indicator h
  have hrep : (fun ω => (I A ω - P.real A) * (I B ω - P.real B)) =
      fun ω => (I (A ∩ B) ω - P.real B * I A ω) - P.real A * I B ω + P.real A * P.real B := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [I, ha, hb] <;> ring
  change (∫ ω, (I A ω - P.real A) * (I B ω - P.real B) ∂P) = _
  rw [hrep, integral_add _ (integrable_const _), integral_sub, integral_sub]
  · simp only [I,integral_const_mul,integral_indicator_one hA,integral_indicator_one hB,
      integral_indicator_one (hA.inter hB),integral_const,measureReal_univ_eq_one,one_smul]
    ring
  · exact hi (hA.inter hB)
  · exact (hi hA).const_mul _
  · exact (hi (hA.inter hB)).sub ((hi hA).const_mul _)
  · exact (hi hB).const_mul _
  · exact ((hi (hA.inter hB)).sub ((hi hA).const_mul _)).sub ((hi hB).const_mul _)

/-- Independence is the zero of the indicator covariance curve. Its sign and
strict ordering therefore agree with those of the local correlation parameter. -/
theorem indicator_correlation_order (m c : ℝ) :
    let C := fun r => curve m c r - Phi m * Phi c
    StrictMonoOn C (Icc (-1:ℝ) 1) ∧ ∀ r ∈ Icc (-1:ℝ) 1,
      (C r < 0 ↔ r < 0) ∧ (C r = 0 ↔ r = 0) ∧ (0 < C r ↔ 0 < r) := by
  dsimp only
  have strict := curve_strictMonoOn m c
  have hz : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun a ha b hb hab => sub_lt_sub_right (strict ha hb hab) _,?_⟩
  intro r hr
  rw [← curve_zero, sub_neg, sub_eq_zero, sub_pos]
  exact ⟨strict.lt_iff_lt hr hz, strict.eq_iff_eq hr hz, strict.lt_iff_lt hz hr⟩

end DRSelection.Gaussian
