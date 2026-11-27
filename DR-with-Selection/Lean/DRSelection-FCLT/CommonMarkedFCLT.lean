import ThresholdCovarianceLink
import MarkedThresholdFCLT

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.Empirical
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ThresholdLimit

/-- The iid marked empirical process and the conditionally drawn, empirically
centered multiplier process converge to the same tight Gaussian law on the
unit threshold interval. All finite marginals use the population covariance
of the marked observations. -/
theorem common_marked_threshold_fclts {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (ind : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P)
    (Y b : S → ℝ) (hY : Measurable Y) (mb : Measurable b)
    {B M : ℝ} (hB : 0 ≤ B) (hb : ∀ s, |b s| ≤ B) (hM : 0 < M)
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (Y ⁻¹' Ioc l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      (∀ (k : ℕ) (t : Fin k → Interval),
        (ν : Measure C(Interval,ℝ)).map (fun z j => z (t j)) =
          (markedGridGaussian P Y b hY mb hB hb (fun j => (t j : ℝ)) : Measure _)) ∧
      (∀ test : Path →ᵇ ℝ,
        Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun d => test (markedPath P Y b hY mb hB hb W n d))) atTop
          (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) ∧
        Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun d => test (markedPath P Y b hY mb hB hb W n d))) atTop
          (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
        (multiplierPath (sampleY W Y n d) (sampleY W b n d) (w n)) ((ν : Measure C(Interval,ℝ)).map embed)) := by
  obtain ⟨ν,tight,marg,empirical⟩ := marked_threshold_fclt P Y b hY mb hB hb hM strips W mw ind law
  refine ⟨ν,tight,marg,empirical,?_⟩
  have pair : Pairwise (fun i j => IndepFun (W i) (W j) μ) := fun _ _ h => ind.indepFun h
  have same (i : ℕ) : IdentDistrib (W i) (W 0) μ μ :=
    ⟨(mw i).aemeasurable,(mw 0).aemeasurable,(law i).trans (law 0).symm⟩
  have law0 : IdentDistrib (W 0) id μ P := ⟨(mw 0).aemeasurable,measurable_id.aemeasurable,by simp [law]⟩
  have hopen (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
      P.real (Y ⁻¹' Ioo l u) ≤ M*(u-l) :=
    (measureReal_mono (μ := P) (preimage_mono Ioo_subset_Ioc_self)).trans (strips l u hl hlu hu)
  apply marked_multiplier_fclt μ P W mw pair same law0 Y b hY mb hB hb hopen Q w hw hi hN ν
  intro m
  obtain ⟨hV,he⟩ := common_grid_covariance P Y b hY mb hB hb m
  exact ⟨hV,(marg _ (fun j => (node m j).val)).trans he⟩

end DRSelection.ThresholdLimit
