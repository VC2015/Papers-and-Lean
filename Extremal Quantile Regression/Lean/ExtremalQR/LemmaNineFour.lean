import ExtremalQR.PoissonSimplicity
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess
noncomputable section
/-- Corrected Lemma 9.4. The mean limit and the Meyer conditions,
including row interpolation, yield the Poisson limit in the vague topology.
Diffuseness of the Radon intensity ensures simplicity. -/
theorem lemma_9_4 {E Ω Ω' : Type*} [Nonempty E] [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω') (X : ℕ → Ω → VaguePointMeasure E) (Y : Ω' → VaguePointMeasure E)
    (mX : ∀ n, Measurable (X n)) (mY : Measurable Y)
    (B : Set (Set E)) (base : IsTopologicalBasis B) (compact : ∀ F ∈ B, IsCompact (closure F))
    (union : ∀ F ∈ B, ∀ C ∈ B, F ∪ C ∈ B) (inter : ∀ F ∈ B, ∀ C ∈ B, F ∩ C ∈ B)
    (bd : ∀ F ∈ B, ∀ᵐ w ∂Q.toMeasure, (Y w).count (frontier F) = 0)
    (m : Measure E) [NoAtoms m] [m.OuterRegular] [IsFiniteMeasureOnCompacts m]
    (poisson : ∀ C : Set E, MeasurableSet C → IsCompact (closure C) →
      MeasurePreserving (fun w => (Y w).count C) Q.toMeasure (poissonMeasure (m C).toNNReal))
    (A : Set E → ℕ → ℕ → Set Ω) (ma : ∀ F ∈ B, ∀ n i, MeasurableSet (A F n i))
    (stat : ∀ F ∈ B, RowStationary P.toMeasure (A F)) (mix : ∀ F ∈ B, MeyerWithInterpolation P.toMeasure (A F))
    (hits : ∀ F ∈ B, ∀ n, ∀ᵐ w ∂P.toMeasure, (X n w).count F = ∑ i ∈ Finset.range n, eventIndicator (A F n i) w)
    (mean : ∀ F ∈ B, Tendsto (fun n => ∫⁻ w, ((X n w).count F:ℝ≥0∞) ∂P) atTop (𝓝 (m F))) :
    Tendsto (fun n => P.map (mX n).aemeasurable) atTop (𝓝 (Q.map mY.aemeasurable)) := by
  exact meyer_point_process_limit P Q X Y mX mY (diffuse_poisson_simple Q.toMeasure Y m poisson)
    B base compact union inter bd m (fun F h => (measure_mono subset_closure).trans_lt (compact F h).measure_lt_top)
    (fun F h => (poisson F (base.isOpen h).measurableSet (compact F h)).map_eq) A ma stat mix hits mean
end
end ExtremalQR.PointProcess
