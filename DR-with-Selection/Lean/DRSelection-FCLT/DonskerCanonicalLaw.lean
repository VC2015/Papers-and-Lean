import OuterWeak
import SampleSymmetrization

/-! The canonical iid product law defines the Donsker property. A concrete iid
realization inherits its HJ limit even if a path is only coordinatewise
measurable: pull back measurable upper and lower bounds separately. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.DonskerMultiplier
variable {Ω S E : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

private def bounds (μ : Measure Ω) (f : Ω → ℝ) : Set ℝ :=
  {a | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g μ ∧ (∀ x, f x ≤ g x) ∧ (∫ x, g x ∂μ) = a}

private theorem below_bounds (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (K : ℝ)
    (b : ∀ x, |f x| ≤ K) : BddBelow (bounds μ f) := by
  refine ⟨-K,?_⟩
  rintro _ ⟨g,_,ig,hg,rfl⟩
  simpa using integral_mono (integrable_const (μ:=μ) (-K)) ig (fun x => (abs_le.mp (b x)).1.trans (hg x))

private theorem nonempty_bounds (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (K : ℝ)
    (b : ∀ x, |f x| ≤ K) : (bounds μ f).Nonempty :=
  ⟨_,fun _ => K,measurable_const,integrable_const _,fun x => (abs_le.mp (b x)).2,rfl⟩

theorem lower_le_upper (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (K : ℝ)
    (b : ∀ x, |f x| ≤ K) : OuterWeak.lower μ f ≤ OuterWeak.upper μ f := by
  change -sInf (bounds μ (fun x => -f x)) ≤ sInf (bounds μ f)
  apply le_csInf (nonempty_bounds μ f K b)
  rintro _ ⟨g,mg,ig,dom,rfl⟩
  apply neg_le.mpr
  apply le_csInf (nonempty_bounds μ _ K (fun x => by simpa using b x))
  rintro _ ⟨v,_,iv,hv,rfl⟩
  rw [← integral_neg]
  exact integral_mono ig.neg iv fun x => (neg_le_neg (dom x)).trans (hv x)

theorem upper_pullback_le (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : Ω → S) (law : MeasurePreserving W μ P) (f : S → ℝ) (K : ℝ) (b : ∀ s, |f s| ≤ K) :
    OuterWeak.upper μ (fun o => f (W o)) ≤ OuterWeak.upper P f := by
  change sInf (bounds μ _) ≤ sInf (bounds P f)
  apply le_csInf (nonempty_bounds P f K b)
  rintro a ⟨g,mg,ig,dom,rfl⟩
  apply csInf_le (below_bounds μ _ K (fun o => b (W o)))
  refine ⟨g ∘ W,mg.comp law.measurable,(law.integrable_comp mg.aestronglyMeasurable).mpr ig,fun o => dom _,?_⟩
  rw [← law.map_eq, integral_map law.measurable.aemeasurable mg.aestronglyMeasurable]
  rfl

/-- The finite-sample outer probabilities can differ between realizations.
Convergence of bounded continuous tests and their negatives on the canonical
product nevertheless gives the same limit on every iid realization. -/
theorem iid_hj_from_canonical {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, Measure (O n)) [∀ n, IsProbabilityMeasure (P n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ∀ n, Ω → O n) (law : ∀ n, MeasurePreserving (W n) μ (P n))
    (X : ∀ n, O n → E) (ν : Measure E)
    (hj : ∀ h : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun o => h (X n o)))
      atTop (𝓝 (∫ z, h z ∂ν))) (h : E →ᵇ ℝ) :
    Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n (W n o)))) atTop (𝓝 (∫ z, h z ∂ν)) := by
  have hn := (hj (-h)).neg
  have low : Tendsto (fun n => -OuterWeak.upper (P n) (fun o => -h (X n o)))
      atTop (𝓝 (∫ z, h z ∂ν)) := by simpa only [BoundedContinuousFunction.neg_apply,integral_neg,neg_neg] using hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low (hj h)
  · intro n
    have lb := upper_pullback_le μ (P n) (W n) (law n) (fun s => -h (X n s)) ‖h‖ (fun s => by
      simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (X n s))
    exact (neg_le_neg lb).trans (lower_le_upper μ _ ‖h‖ fun o => by
      simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (X n (W n o)))
  · intro n
    exact upper_pullback_le μ (P n) (W n) (law n) (fun s => h (X n s)) ‖h‖ (fun s => h.norm_coe_le_norm _)

end DRSelection.DonskerMultiplier
