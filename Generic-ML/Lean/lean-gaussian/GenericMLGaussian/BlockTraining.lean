import GenericMLGaussian.TrainingKernel

/-! A conditional row can contain a random number of blocks. A finite-row
bound needs only a lower bound on this number and an upper bound on the
conditional mean drift. These two restrictions may depend on the requested
accuracy. They need not hold on a single fixed training event. -/
open MeasureTheory ProbabilityTheory Filter Set
namespace GenericML.BlockTraining
noncomputable section

/-- Lift a uniform finite-row bound to the conditional law in outer
probability and to the unconditional law, simultaneously over test sets. -/
theorem randomBlockLimit {ι C E : Type*} {l : Filter ι} {H : ι → Type*}
    [∀ i, MeasurableSpace (H i)] [MeasurableSpace E]
    (μ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (μ i)]
    (κ : ∀ i, Kernel (H i) E) [∀ i, IsMarkovKernel (κ i)]
    (sets : C → Set E) (msets : ∀ R, MeasurableSet (sets R))
    (ref : C → ℝ) (href : ∀ R, ref R ∈ Icc 0 1)
    (reg : ∀ i, Set (H i)) (mreg : ∀ i, MeasurableSet (reg i))
    (regular : ∀ p > 0, ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ p)
    (g : ∀ i, H i → ℕ) (mg : ∀ i, Measurable (g i))
    (grow : ∀ N, ∀ p > 0, ∀ᶠ i in l, (μ i).real {h | g i h < N} ≤ p)
    (drift : ∀ i, H i → ℝ) (mdrift : ∀ i, Measurable (drift i))
    (small : ∀ r > 0, ∀ p > 0, ∀ᶠ i in l, (μ i).real {h | r ≤ drift i h} ≤ p)
    (row : ∀ r > 0, ∃ N : ℕ, ∃ η > 0, ∀ i h, h ∈ reg i → N ≤ g i h →
      drift i h < η → ∀ R, |(κ i h).real (sets R) - ref R| ≤ r)
    (e p : ℝ) (he : 0 < e) (hp : 0 < p) :
    ∀ᶠ i in l,
      (μ i).real {h | ∃ R, e < |(κ i h).real (sets R) - ref R|} ≤ p ∧
      ∀ R, |(κ i ∘ₘ μ i).real (sets R) - ref R| ≤ e := by
  have he2 : 0 < e / 2 := by positivity
  obtain ⟨N, η, hη, hr⟩ := row (e/2) he2
  let good (i : ι) : Set (H i) := reg i ∩ {h | N ≤ g i h} ∩ {h | drift i h < η}
  have mgood (i : ι) : MeasurableSet (good i) :=
    ((mreg i).inter (measurableSet_le measurable_const (mg i))).inter
      (measurableSet_lt (mdrift i) measurable_const)
  have rare (a : ℝ) (ha : 0 < a) : ∀ᶠ i in l, (μ i).real (good i)ᶜ ≤ a := by
    have h3 : 0 < a/3 := by positivity
    filter_upwards [regular (a/3) h3, grow N (a/3) h3, small η hη (a/3) h3]
      with i hreg hg hD
    have incl : (good i)ᶜ ⊆ ((reg i)ᶜ ∪ {h | g i h < N}) ∪ {h | η ≤ drift i h} := by
      intro h hh
      by_cases regularH : h ∈ reg i
      · by_cases many : N ≤ g i h
        · by_cases low : drift i h < η
          · exact (hh ⟨⟨regularH,many⟩,low⟩).elim
          · exact Or.inr (le_of_not_gt low)
        · exact Or.inl (Or.inr (lt_of_not_ge many))
      · exact Or.inl (Or.inl regularH)
    have b := (measureReal_mono (μ := μ i) incl).trans (measureReal_union_le _ _)
    have b' := measureReal_union_le (μ := μ i) (reg i)ᶜ {h | g i h < N}
    linarith
  filter_upwards [rare p hp, rare (e/2) he2] with i hbad hexp
  have bound : ∀ h ∈ good i, ∀ R, |(κ i h).real (sets R) - ref R| ≤ e/2 :=
    fun h hh => hr i h hh.1.1 hh.1.2 hh.2
  constructor
  · exact (GaussianOLS.conditionalRowFailure (μ i) (fun h R => (κ i h).real (sets R)) ref
      (good i) e (fun h hh R => (bound h hh R).trans (by linarith))).trans hbad
  · intro R
    have integ : Integrable (fun h => (κ i h).real (sets R)) (μ i) := by
      apply (integrable_const (1:ℝ)).mono'
      · exact ((κ i).measurable_coe (msets R)).ennreal_toReal.aestronglyMeasurable
      · exact .of_forall fun h => by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
    have mix := GaussianOLS.mixRegularRows (μ i) (fun h => (κ i h).real (sets R)) (ref R)
      (e/2) (good i) (mgood i) integ he2.le (fun h => ⟨measureReal_nonneg,measureReal_le_one⟩)
      (href R) (fun h hh => bound h hh R)
    have eq : (∫ h, (κ i h).real (sets R) ∂μ i) = (κ i ∘ₘ μ i).real (sets R) := by
      change (∫ h, ((κ i h) (sets R)).toReal ∂μ i) = ((κ i ∘ₘ μ i) (sets R)).toReal
      rw [Measure.bind_apply (msets R) (κ i).aemeasurable,integral_toReal
        ((κ i).measurable_coe (msets R)).aemeasurable (.of_forall fun h => measure_lt_top _ _)]
    rw [← eq]
    linarith
end
end GenericML.BlockTraining
