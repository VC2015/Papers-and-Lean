import ExtremalQR.InterpolatedMeyerLaw
import ExtremalQR.PoissonWindow
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess
noncomputable section

private theorem poisson_zero_mass (r : ℝ≥0) : (poissonMeasure r).real {0} = Real.exp (-(r:ℝ)) := by
  rw [Measure.real,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal (poissonPMFReal r 0)).toReal = _
  simp [poissonPMFReal,Real.exp_nonneg]

private theorem poisson_extended_mean (r : ℝ≥0) : (∫⁻ n : ℕ, (n:ℝ≥0∞) ∂poissonMeasure r) = r := by
  simpa only [ENNReal.ofReal_natCast,poisson_mean_count,ENNReal.ofReal_coe_nnreal] using
    (ofReal_integral_eq_lintegral_ofReal (poisson_integrable_count r) (ae_of_all _ fun n => Nat.cast_nonneg n)).symm

/-- Expected window counts in a triangular row, computed from the
stationary indicator marginals. No independence within the row is used. -/
theorem mean_row_events {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → ℕ → Set Ω) (ma : ∀ n i, MeasurableSet (A n i)) (stat : RowStationary P A) (n : ℕ) :
    (∫ w, ((∑ i ∈ Finset.range n, eventIndicator (A n i) w : ℕ):ℝ) ∂P) = (n:ℝ)*P.real (A n 0) := by
  classical
  have eq (w i) : (eventIndicator (A n i) w:ℝ) = (A n i).indicator (fun _ => (1:ℝ)) w := by
    by_cases h : w ∈ A n i <;> simp [eventIndicator,h]
  simp only [Nat.cast_sum,eq]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (ma n i))]
  simp only [integral_indicator_const _ (ma n _),smul_eq_mul,mul_one,stationary_hit_marginal P A ma stat n,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem row_count_void {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) :
    {w | (∑ i ∈ Finset.range n, eventIndicator (A i) w) = 0} = chunkVoid A 0 n := by
  classical
  ext w
  simp [chunkVoid,Finset.sum_eq_zero_iff,eventIndicator,indicator_apply,Finset.filter_eq_empty_iff]

/-- The corrected Meyer theorem as a weak law on the full point-measure
space, for the given simple Poisson target of intensity m. The count law
of the target determines both its void probability and its mean. -/
theorem meyer_point_process_limit {E Ω Ω' : Type*} [Nonempty E] [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω') (X : ℕ → Ω → VaguePointMeasure E) (Y : Ω' → VaguePointMeasure E)
    (mX : ∀ n, Measurable (X n)) (mY : Measurable Y) (simple : ∀ᵐ w ∂Q.toMeasure, (Y w).Simple)
    (B : Set (Set E)) (base : IsTopologicalBasis B) (compact : ∀ F ∈ B, IsCompact (closure F))
    (union : ∀ F ∈ B, ∀ C ∈ B, F ∪ C ∈ B) (inter : ∀ F ∈ B, ∀ C ∈ B, F ∩ C ∈ B)
    (bd : ∀ F ∈ B, ∀ᵐ w ∂Q.toMeasure, (Y w).count (frontier F) = 0)
    (m : Measure E) (finite : ∀ F ∈ B, m F < ∞)
    (poisson : ∀ F ∈ B, Q.toMeasure.map (fun w => (Y w).count F) = poissonMeasure (m F).toNNReal)
    (A : Set E → ℕ → ℕ → Set Ω) (ma : ∀ F ∈ B, ∀ n i, MeasurableSet (A F n i))
    (stat : ∀ F ∈ B, RowStationary P.toMeasure (A F)) (mix : ∀ F ∈ B, MeyerWithInterpolation P.toMeasure (A F))
    (hits : ∀ F ∈ B, ∀ n, ∀ᵐ w ∂P.toMeasure, (X n w).count F = ∑ i ∈ Finset.range n, eventIndicator (A F n i) w)
    (mean : ∀ F ∈ B, Tendsto (fun n => ∫⁻ w, ((X n w).count F:ℝ≥0∞) ∂P) atTop (𝓝 (m F))) :
    Tendsto (fun n => P.map (mX n).aemeasurable) atTop (𝓝 (Q.map mY.aemeasurable)) := by
  have my F (h : F ∈ B) : Measurable (fun w => (Y w).count F) := (VaguePointMeasure.measurable_open_count F (base.isOpen h) (compact F h)).comp mY
  have target F (h : F ∈ B) : (∫⁻ w, ((Y w).count F:ℝ≥0∞) ∂Q) = m F := by
    rw [← lintegral_map (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))) (my F h),poisson F h,poisson_extended_mean,
      ENNReal.coe_toNNReal (finite F h).ne]
  apply lemma_9_3 P Q X Y mX mY simple B base compact union inter bd _ (fun F h => (target F h) ▸ finite F h)
    (fun F h => (target F h) ▸ mean F h)
  intro F h
  have mx n : Measurable (fun w => (X n w).count F) := (VaguePointMeasure.measurable_open_count F (base.isOpen h) (compact F h)).comp (mX n)
  have realmean (n) : (∫⁻ w, ((X n w).count F:ℝ≥0∞) ∂P).toReal = (n:ℝ)*P.toMeasure.real (A F n 0) := by
    have r := integral_toReal ((measurable_of_countable (fun a : ℕ => (a:ℝ≥0∞))).comp (mx n)).aemeasurable
      (ae_of_all P.toMeasure (fun w => (ENNReal.natCast_ne_top ((X n w).count F)).lt_top))
    simp only [Function.comp_apply,ENNReal.toReal_natCast] at r
    rw [← r,← mean_row_events P.toMeasure (A F) (ma F h) (stat F h) n]
    exact integral_congr_ae ((hits F h n).mono fun w eq => by simp [eq])
  have rate := ((ENNReal.tendsto_toReal (finite F h).ne).comp (mean F h)).congr realmean
  have v := meyer_event_void P.toMeasure (A F) (ma F h) (stat F h) (mix F h) (m F).toReal ENNReal.toReal_nonneg rate
  have v0 : Q.toMeasure.real {w | (Y w).count F = 0} = Real.exp (-(m F).toReal) := by
    have h0 := congrArg ENNReal.toReal (Measure.map_apply (μ := Q.toMeasure) (my F h) (measurableSet_singleton 0))
    rw [poisson F h] at h0
    exact h0.symm.trans (poisson_zero_mass _)
  rw [v0]
  apply v.congr
  intro n
  rw [← row_count_void]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hits F h n] with w eq
  change ((∑ i ∈ Finset.range n, eventIndicator (A F n i) w) = 0) = ((X n w).count F = 0)
  rw [eq]
end
end ExtremalQR.PointProcess
