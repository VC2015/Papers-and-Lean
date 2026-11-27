import HJConditionalDelta
import HJDelta
import VectorIntervalGrid

open Set Filter MeasureTheory DRSelection.Bootstrap
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta

/-- Compact continuous vector-path sets embed as compact tangent sets in the
uniform space of bounded vector paths. -/
theorem tightIn_vector_paths {d : ℕ} (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)))
    (tight : IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))}) :
    TightIn (ν.map (vectorEmbed_continuous d).measurable.aemeasurable) (Set.range (vectorEmbed d)) := by
  intro ε hε
  obtain ⟨η,hη,hηε⟩ := exists_between hε
  obtain ⟨K,hK,hm⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight η hη
  have hc := hK.image (vectorEmbed_continuous d)
  refine ⟨vectorEmbed d '' K,hc,image_subset_range _ _,?_⟩
  rw [ProbabilityMeasure.map_apply' _ _ hc.isClosed.measurableSet.compl]
  exact ((measure_mono (compl_subset_compl.mpr (subset_preimage_image _ K))).trans
    (hm _ (Set.mem_singleton _))).trans_lt hηε

/-- The ordinary nonlinear statistic and its moving-base bootstrap increment
inherit the same derivative-image law from a common continuous vector-process
limit. The estimated sample paths can be discontinuous and nonmeasurable in
the data. -/
theorem vector_path_hj_bootstrap_delta {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {A W : ℕ → Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]
    (base : ∀ n, A n → Fin d → IntervalPaths.Path) (B : ∀ n, A n → W n → Fin d → IntervalPaths.Path)
    (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) (tight : IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))})
    {f : (Fin d → IntervalPaths.Path) → F} {D : Set (Fin d → IntervalPaths.Path)} {x : Fin d → IntervalPaths.Path}
    {L : (Fin d → IntervalPaths.Path) →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D (Set.range (vectorEmbed d)) x L)
    (ht : Tendsto t atTop (𝓝 0)) (positive : ∀ᶠ n in atTop, 0 < t n)
    (mB : ∀ n u, AEMeasurable (B n u) (Q n))
    (mY : ∀ n u, AEMeasurable (fun w => change f (x+t n • base n u) (t n) (B n u w)) (Q n))
    (dom : Tendsto (fun n => (P n) {u | x+t n • base n u ∉ D}) atTop (𝓝 0))
    (domB : VanishesInOuterProbability P (fun n u => (Q n).real {w | (x+t n • base n u)+t n • B n u w ∉ D})) :
    let target := (ν : Measure (Fin d → C(Interval,ℝ))).map (vectorEmbed d)
    (∀ g : (Fin d → IntervalPaths.Path) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun u => g (base n u)))
      atTop (𝓝 (∫ z, g z ∂target))) →
    VanishesInOuterProbability P (fun n u => lawGap (Q n) (B n u) target) →
    (∀ g : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun u => g (change f x (t n) (base n u)))) atTop
      (𝓝 (∫ y, g y ∂target.map L)) ∧
      Tendsto (fun n => OuterWeak.lower (P n) (fun u => g (change f x (t n) (base n u)))) atTop
      (𝓝 (∫ y, g y ∂target.map L))) ∧
    VanishesInOuterProbability P (fun n u => lawGap (Q n)
      (fun w => change f (x+t n • base n u) (t n) (B n u w)) (target.map L)) := by
  intro target hj boot
  let νpath := ν.map (vectorEmbed_continuous d).measurable.aemeasurable
  have hT := tightIn_vector_paths ν tight
  refine ⟨fun g => hj_delta_method (fun n => ⟨P n,inferInstance⟩) base (μ:=νpath)
    deriv ht positive hj hT dom g,?_⟩
  apply hj_conditional_delta_method P Q base B νpath νpath deriv _ ht positive hj hT hT mB boot _ domB mY
  · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    exact ⟨v+w,rfl⟩
  · simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp dom

end DRSelection.HadamardDelta
