import DonskerFiniteOracle

/-! Mixed finite-dimensional marginals of the joint limit used by the
finite-threshold delta method. The covariance of each list is computed on
the original observation law, including repeated score or covariate indices. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.JointScore DRSelection.IntervalDR DRSelection.CLT
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
variable {S O Z I : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace Z]
  [TopologicalSpace I] {d : ℕ}

def finiteMixedRead {a : ℕ} (points : Fin a → Fin d ⊕ I) (z : (Fin d → ℝ) × (I →ᵇ ℝ)) : Fin a → ℝ :=
  fun j => (points j).elim z.1 z.2

def finiteMixedRow (ψ : Fin d → S → ℝ) (m : Z → I →ᵇ ℝ) (proj : S → Z) (j : Fin d ⊕ I) (s : S) :=
  j.elim (fun i => ψ i s) (fun i => m (proj s) i)

theorem finite_mixed_row_measurable (ψ : Fin d → S → ℝ) (m : Z → I →ᵇ ℝ) (proj : S → Z)
    (hs : ∀ i, Measurable (ψ i)) (h : ∀ i, Measurable (fun z => m z i)) (mp : Measurable proj) (j : Fin d ⊕ I) :
    Measurable (finiteMixedRow ψ m proj j) := by
  cases j with
  | inl i => exact hs i
  | inr i => exact (h i).comp mp

theorem finite_mixed_row_lp (ψ : Fin d → S → ℝ) (m : Z → I →ᵇ ℝ) (proj : S → Z)
    {P : Measure S} {Pz : Measure Z} (hs : ∀ i, MemLp (ψ i) 2 P) (h : ∀ i, MemLp (fun z => m z i) 2 Pz)
    (pres : MeasurePreserving proj P Pz) (j : Fin d ⊕ I) : MemLp (finiteMixedRow ψ m proj j) 2 P := by
  cases j with
  | inl i => exact hs i
  | inr i => exact (h i).comp_measurePreserving pres

variable [DiscreteTopology I] [MeasurableSpace ((Fin d → ℝ) × (I →ᵇ ℝ))] [BorelSpace ((Fin d → ℝ) × (I →ᵇ ℝ))]

/-- The mixed finite evaluations of the HJ law given by
`finite_score_donsker_union` have the singular or nonsingular joint
Gaussian law of the corresponding rows. -/
theorem finite_donsker_mixed_grid_law (μ : ProbabilityMeasure O) (P : Measure S) [IsProbabilityMeasure P]
    (X : ℕ → O → S) (mx : ∀ i, Measurable (X i)) (iid : iIndepFun X (μ : Measure O))
    (law : ∀ i, (μ : Measure O).map (X i)=P) (ψ : Fin d → S → ℝ)
    (mψ : ∀ i, Measurable (ψ i)) (lpψ : ∀ i, MemLp (ψ i) 2 P)
    (Pz : Measure Z) (proj : S → Z) (pres : MeasurePreserving proj P Pz)
    (m : Z → I →ᵇ ℝ) (hm : ∀ i, Measurable (fun z => m z i)) (lp : ∀ i, MemLp (fun z => m z i) 2 Pz)
    (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂Pz‖ ≤ C)
    (ν : ProbabilityMeasure ((Fin d → ℝ) × (I →ᵇ ℝ)))
    (hj : ∀ h : ((Fin d → ℝ) × (I →ᵇ ℝ)) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o =>
      h (scaledGridSum (fun i => jointRow P ψ ∘ X i) n o, canonicalCovariateProcess m (populationClass Pz m bounded) n
        (fun i => proj (X i.val o))))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _))))
    {a : ℕ} (points : Fin a → Fin d ⊕ I) :
    (ν : Measure ((Fin d → ℝ) × (I →ᵇ ℝ))).map (finiteMixedRead points) =
      (jointGridLaw P (fun i => finiteMixedRow ψ m proj (points i))
        (fun i => finite_mixed_row_measurable ψ m proj mψ hm pres.measurable (points i))
        (fun i => finite_mixed_row_lp ψ m proj lpψ lp pres (points i)) : Measure _) := by
  let R := finiteMixedRead points
  have con : Continuous R := by
    apply continuous_pi
    intro i
    change Continuous (fun z : (Fin d → ℝ) × (I →ᵇ ℝ) => (points i).elim z.1 z.2)
    cases points i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact BoundedContinuousFunction.continuous_eval_const.comp continuous_snd
  let Y := fun n o => (scaledGridSum (fun i => jointRow P ψ ∘ X i) n o,
    canonicalCovariateProcess m (populationClass Pz m bounded) n (fun i => proj (X i.val o)))
  let g := fun i => finiteMixedRow ψ m proj (points i)
  have mg i := finite_mixed_row_measurable ψ m proj mψ hm pres.measurable (points i)
  have h2 i := finite_mixed_row_lp ψ m proj lpψ lp pres (points i)
  let V := fun i => jointRow P g ∘ X i
  have mV i := (measurable_jointRow P g mg).comp (mx i)
  have eq (n : ℕ) (o : O) : R (Y n o) = scaledGridSum V n o := by
    funext i
    unfold R finiteMixedRead
    cases e : points i with
    | inl j =>
      change _ = (Real.sqrt n)⁻¹ * ∑ k : Fin n, (g i (X k.val o) - ∫ s, g i s ∂P)
      simp only [g,e,finiteMixedRow,Sum.elim_inl]
      rfl
    | inr j =>
      change (canonicalCovariateProcess m (populationClass Pz m bounded) n (fun i => proj (X i.val o))) j =
        (Real.sqrt n)⁻¹ * ∑ k : Fin n, (g i (X k.val o) - ∫ s, g i s ∂P)
      have eq := integral_map (μ:=P) pres.measurable.aemeasurable (hm j).aestronglyMeasurable
      rw [pres.map_eq] at eq
      simp only [g,e,finiteMixedRow,Sum.elim_inr,canonicalCovariateProcess,BoundedContinuousFunction.smul_apply,
        BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.sub_apply,populationClass_apply,smul_eq_mul,eq]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map con.measurable.aemeasurable h.continuous.aestronglyMeasurable]
  let test := h.compContinuous ⟨R,con⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (joint_grid_clt (μ : Measure O) P X mx iid law g mg h2) h
  apply tendsto_nhds_unique (hj test)
  apply ht.congr
  intro n
  have mm := measurable_scaledGridSum V mV n
  change (∫ z, h z ∂(μ : Measure O).map (scaledGridSum V n)) = OuterWeak.upper μ (fun o => h (R (Y n o)))
  simp only [eq]
  rw [integral_map mm.aemeasurable h.continuous.aestronglyMeasurable]
  exact (OuterWeak.expectations_of_measurable _ _ (h.continuous.measurable.comp mm)
    ((integrable_const ‖h‖).mono' (h.continuous.measurable.comp mm).aestronglyMeasurable
    (ae_of_all _ fun o => h.norm_coe_le_norm _))).1.symm

end DRSelection.TwoClass
