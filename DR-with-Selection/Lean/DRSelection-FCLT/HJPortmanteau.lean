import OuterWeak

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.OuterWeak

/-- A bounded nonnegative cutoff equal to one on an exceptional set dominates
the outer probability of the set through its upper expectation. -/
theorem measureReal_le_upper_of_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (f : Ω → ℝ)
    (hpos : ∀ w, 0 ≤ f w) (hone : ∀ w, f w ≤ 1) (hA : ∀ w ∈ A, 1 ≤ f w) :
    P.real A ≤ upper P f := by
  apply le_csInf
  · exact ⟨_,fun _ => 1,measurable_const,integrable_const _,hone,rfl⟩
  · rintro _ ⟨g,_,ig,maj,rfl⟩
    have hs : A ⊆ {w | 1 ≤ g w} := fun w hw => (hA w hw).trans (maj w)
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P (fun w => (hpos w).trans (maj w))) ig 1
    exact (measureReal_mono hs).trans (by simpa using hmark)

/-- The closed-set upper bound of the portmanteau theorem holds for
nonmeasurable inputs with convergent upper expectations. -/
theorem hj_limsup_closed
    {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (O n)) (X : ∀ n, O n → E) (μ : ProbabilityMeasure E)
    (hj : ∀ g : E →ᵇ ℝ, Tendsto (fun n => upper (P n) (fun w => g (X n w))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E)))) {F : Set E} (hF : IsClosed F) :
    atTop.limsup (fun n => (P n : Measure (O n)) ((X n) ⁻¹' F)) ≤ (μ : Measure E) F := by
  let test := fun k => BoundedContinuousFunction.comp ((↑) : ℝ≥0 → ℝ)
    (show LipschitzWith 1 ((↑) : ℝ≥0 → ℝ) from isometry_subtype_coe.lipschitz) (hF.apprSeq k)
  apply ge_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ : Measure E))
  apply Eventually.of_forall
  intro k
  rw [lintegral_coe_eq_integral (hF.apprSeq k) ((test k).integrable _)]
  have conv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hj (test k))
  apply (limsup_le_limsup ?_).trans_eq conv.limsup_eq
  apply Eventually.of_forall
  intro n
  have h := measureReal_le_upper_of_cutoff (P n : Measure (O n)) ((X n) ⁻¹' F)
    (fun w => test k (X n w)) (fun w => NNReal.coe_nonneg _)
    (fun w => by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF k (X n w))
    (fun w hw => by
      change (1:ℝ) ≤ (hF.apprSeq k (X n w):ℝ)
      rw [HasOuterApproxClosed.apprSeq_apply_eq_one hF k hw]
      rfl)
  exact (ofReal_measureReal (μ := (P n : Measure (O n))) (s := (X n) ⁻¹' F)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

end DRSelection.OuterWeak
