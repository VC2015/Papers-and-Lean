import HJDelta
import IntervalPaths

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta
open DRSelection.GaussianDyadic DRSelection.IntervalPaths

/-- Compact subsets of the continuous-path space remain compact in the
sup-norm space of bounded paths. Their images supply compact tangent sets
with arbitrarily large probability under the embedded oracle law. -/
theorem tightIn_continuous_paths (ν : ProbabilityMeasure C(Interval,ℝ))
    (tight : IsTightMeasureSet {(ν : Measure C(Interval,ℝ))}) :
    TightIn (ν.map measurable_embed.aemeasurable) (Set.range embed) := by
  intro ε hε
  obtain ⟨η,hη,hηε⟩ := exists_between hε
  obtain ⟨K,hK,hm⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight η hη
  have hc := hK.image continuous_embed
  refine ⟨embed '' K,hc,image_subset_range _ _,?_⟩
  rw [ProbabilityMeasure.map_apply' _ _ hc.isClosed.measurableSet.compl]
  exact ((measure_mono (compl_subset_compl.mpr (subset_preimage_image embed K))).trans
    (hm _ (Set.mem_singleton _))).trans_lt hηε

/-- An oracle limit carried by continuous paths allows the functional to
be differentiated only along continuous directions. The input may have
discontinuous paths at every finite sample size. -/
theorem continuous_path_hj_delta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    (P : ∀ n, ProbabilityMeasure (O n)) (V : ∀ n, O n → IntervalPaths.Path)
    (ν : ProbabilityMeasure C(Interval,ℝ)) (tight : IsTightMeasureSet {(ν : Measure C(Interval,ℝ))})
    {f : IntervalPaths.Path → F} {D : Set IntervalPaths.Path} {x : IntervalPaths.Path}
    {L : IntervalPaths.Path →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D (Set.range embed) x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hj : ∀ g : IntervalPaths.Path →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun w => g (V n w))) atTop
      (𝓝 (∫ z, g z ∂(ν : Measure C(Interval,ℝ)).map embed)))
    (domain : Tendsto (fun n => (P n : Measure (O n)) {w | x+t n • V n w ∉ D}) atTop (𝓝 0))
    (g : F →ᵇ ℝ) :
    let law := ((ν : Measure C(Interval,ℝ)).map embed).map L
    Tendsto (fun n => OuterWeak.upper (P n) (fun w => g (change f x (t n) (V n w)))) atTop
      (𝓝 (∫ y, g y ∂law)) ∧
    Tendsto (fun n => OuterWeak.lower (P n) (fun w => g (change f x (t n) (V n w)))) atTop
      (𝓝 (∫ y, g y ∂law)) :=
  hj_delta_method P V (μ := ν.map measurable_embed.aemeasurable) deriv ht hp hj (tightIn_continuous_paths ν tight) domain g

end DRSelection.HadamardDelta
