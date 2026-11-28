import ExtremalQR.MarkedArrivals

/-! We compare (4.6) directly with the finite Poisson window used for the
empirical count limits. Given its size, the reference window has independent
uniform times and independent marks. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace ExtremalQR.PointProcess
noncomputable section

/-- Uniform time on the interval, paired with the original mark distribution. -/
def windowLocation {D : Type*} [MeasurableSpace D] (ν : Measure D) (a T : ℝ) : Measure (ℝ × D) :=
  (ProbabilityTheory.cond volume (Ioc a T)).prod ν

private theorem uniform_interval_prob {a T : ℝ} (h : a < T) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Ioc a T)) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top

private theorem uniform_integral {a T : ℝ} (ha : a < T) (g : ℝ → ℝ) :
    (∫ s, g s ∂ProbabilityTheory.cond volume (Ioc a T)) = (∫ s in a..T, g s)/(T-a) := by
  rw [ProbabilityTheory.cond,integral_smul_measure,Real.volume_Ioc,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.le),intervalIntegral.integral_of_le ha.le]
  simp [smul_eq_mul,div_eq_inv_mul]

private theorem location_integral {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (q : ℝ → D → ℝ) (mq : Measurable (Function.uncurry q))
    (bq : ∀ t x, |q t x| ≤ 1) {a T : ℝ} (ha : a < T) :
    (∫ z, q z.1 z.2 ∂windowLocation ν a T) = (∫ s in a..T, ∫ x, q s x ∂ν)/(T-a) := by
  letI := uniform_interval_prob ha
  have integ : Integrable (Function.uncurry q) (windowLocation ν a T) := by
    unfold windowLocation
    exact (integrable_const (1:ℝ)).mono' mq.aestronglyMeasurable (.of_forall fun z => bq z.1 z.2)
  exact (integral_prod _ integ).trans (uniform_integral ha _)

/-- For each n, the expectation on the event of n exponential arrivals equals
the Poisson probability of n times the expectation for n independent marked
uniform locations. The equality holds for product tests before summing over n. -/
theorem arrivals_match_uniform_window {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (q : ℝ → D → ℝ) (mq : Measurable (Function.uncurry q))
    (cq : ∀ x, Continuous fun s => q s x) (bq : ∀ s x, |q s x| ≤ 1)
    (n : ℕ) (a T : ℝ) (ha : a < T) :
    (∫ z, arrivalWeight q T n a z ∂Measure.pi (fun _ => (expMeasure 1).prod ν)) =
      poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n *
        (∫ z : Fin n → ℝ × D, ∏ i, q (z i).1 (z i).2
          ∂Measure.pi (fun _ => windowLocation ν a T)) := by
  letI := uniform_interval_prob ha
  let M : Fin n → MeasureSpace (ℝ × D) := fun _ => ⟨windowLocation ν a T⟩
  have prod := @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ × D)
    (fun _ z => q z.1 z.2) M (fun _ => by
      change SigmaFinite (windowLocation ν a T); unfold windowLocation; infer_instance)
  change (∫ z : Fin n → ℝ × D, ∏ i, q (z i).1 (z i).2 ∂Measure.pi (fun _ => windowLocation ν a T)) =
    ∏ _i : Fin n, ∫ z, q z.1 z.2 ∂windowLocation ν a T at prod
  rw [prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin,location_integral ν q mq bq ha,
    marked_arrival_window ν q mq cq bq n a T ha.le,poissonPMFReal,NNReal.coe_mk,div_pow]
  have h : T-a ≠ 0 := (sub_pos.mpr ha).ne'
  field_simp
  ring

end
end ExtremalQR.PointProcess
