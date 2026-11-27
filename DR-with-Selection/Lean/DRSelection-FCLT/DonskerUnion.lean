import DonskerUnionDelta
import DonskerNetApprox
import IntervalPaths

/-! The score and covariate empirical processes have a joint limit even
when they are dependent. Applying marginal conditional multiplier limits
to the two restrictions of the same draw identifies the bootstrap limit
without an independent assumption about grid oscillations. -/

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.JointScore DRSelection.IntervalPaths
open scoped Topology BoundedContinuousFunction

noncomputable section
namespace DRSelection.TwoClass

/-- Reindex the score coordinates by coefficient and threshold, retaining
the complete covariate block as the second component. -/
noncomputable def scoreAndCovariates (d : ℕ) (I : Type*) [TopologicalSpace I] [DiscreteTopology I] :
    PairPath (Fin d × Time) I →L[ℝ] ((Fin d → Path) × (I →ᵇ ℝ)) :=
  (ContinuousLinearMap.pi (fun j : Fin d => restrictBlock (fun t : Time => Sum.inl (j,t)))).prod
    (restrictBlock Sum.inr)

theorem scoreAndCovariates_score (d : ℕ) (I : Type*) [TopologicalSpace I] [DiscreteTopology I]
    (z : PairPath (Fin d × Time) I) (j : Fin d) (t : Time) :
    (scoreAndCovariates d I z).1 j t = z (.inl (j,t)) := rfl

theorem scoreAndCovariates_covariate (d : ℕ) (I : Type*) [TopologicalSpace I] [DiscreteTopology I]
    (z : PairPath (Fin d × Time) I) (i : I) :
    (scoreAndCovariates d I z).2 i = z (.inr i) := rfl

/-- Both modes of convergence pass through a continuous linear reindexing,
with the same image of the original joint law in each. -/
theorem union_linear_image {U F O : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ] {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (X : ℕ → O → U) (Z : ∀ n, O → V n → U) (ν : ProbabilityMeasure U) (L : U →L[ℝ] F)
    (ordinary : ∀ h : U →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o)))
      atTop (𝓝 (∫ z, h z ∂(ν : Measure U))))
    (multiplier : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (Z n o) (ν : Measure U))) :
    (∀ h : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (L (X n o)))) atTop
      (𝓝 (∫ z, h z ∂(ν : Measure U).map L))) ∧
    VanishesInOuterProbability (fun _ => μ)
      (fun n o => lawGap (Q n) (fun v => L (Z n o v)) ((ν : Measure U).map L)) := by
  constructor
  · intro h
    rw [integral_map L.continuous.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact ordinary (h.compContinuous ⟨L,L.continuous⟩)
  · intro ε hε
    have hC : 0 < 1 + ‖L‖ := by positivity
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (multiplier _ (div_pos hε hC))
    intro n
    apply measureReal_mono (μ:=μ) _ (measure_ne_top _ _)
    intro o ho
    apply (div_lt_iff₀ hC).mpr
    simpa only [mul_comm] using lt_of_lt_of_le ho (HadamardDelta.lawGap_linear (Q n) (Z n o) (ν : Measure U) L)

variable {A B : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace (A →ᵇ ℝ)] [BorelSpace (A →ᵇ ℝ)] [MeasurableSpace (B →ᵇ ℝ)] [BorelSpace (B →ᵇ ℝ)]
    {EA EB : Type*} [MetricSpace EA] [CompleteSpace EA] [SecondCountableTopology EA]
    [MeasurableSpace EA] [BorelSpace EA] [MetricSpace EB] [CompleteSpace EB]
    [SecondCountableTopology EB] [MeasurableSpace EB] [BorelSpace EB]
    {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]

/-- Two marginal Donsker limits and their conditional multiplier analogues
determine the joint law of both classes. Its mixed Gaussian grid laws are
computed from the common observation distribution. -/
theorem common_union_from_marginals (a : GridSupport A EA) (b : GridSupport B EB)
    (νA : Measure EA) [IsProbabilityMeasure νA] (νB : Measure EB) [IsProbabilityMeasure νB]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i) = P)
    (G : S → PairPath A B) (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    (X : ℕ → O → PairPath A B) (row : ∀ n o t, X n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G (W i.val o) t - ∫ s, G s t ∂P))
    (ordinaryA : ∀ h : (A →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (blockPath Sum.inl (X n o))))
      atTop (𝓝 (∫ z, h (a.view z) ∂νA)))
    (ordinaryB : ∀ h : (B →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (blockPath Sum.inr (X n o))))
      atTop (𝓝 (∫ z, h (b.view z) ∂νB)))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let F := fun n (o : O) => sharedSum (fun i : Fin n => G (W i.val o)) (w n)
    VanishesInOuterProbability (fun _ => μ)
      (fun n o => lawGap (Q n) (fun v => blockPath Sum.inl (F n o v)) (νA.map a.view)) →
    VanishesInOuterProbability (fun _ => μ)
      (fun n o => lawGap (Q n) (fun v => blockPath Sum.inr (F n o v)) (νB.map b.view)) →
    ∃ ν : ProbabilityMeasure (PairPath A B), IsTightMeasureSet {(ν : Measure (PairPath A B))} ∧
      (∀ m, (ν : Measure (PairPath A B)).map (readGrid (joinPoint (a.point m) (b.point m))) =
        (jointGridLaw P (fun j s => G s (joinPoint (a.point m) (b.point m) j)) (fun _ => mg _) (fun _ => h2 _) : Measure _)) ∧
      (∀ h : PairPath A B →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _))) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => h (X n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (F n o) (ν : Measure _)) := by
  intro F bootA bootB
  obtain ⟨ν,tight,grid,ordinary,conditional⟩ :=
    common_two_class_fclt a b νA νB μ P W mw iid law G mg h2 X row ordinaryA ordinaryB
  refine ⟨ν,tight,grid,ordinary,conditional Q w hw hi hN ?_ ?_⟩
  · intro δ κ η hδ hκ hη
    apply marginal_multiplier_approx a νA μ Q (fun n o v => blockPath Sum.inl (F n o v)) _ bootA hδ hκ hη
    intro n o
    exact (restrictBlock (B:=B) (A:=A) Sum.inl).continuous.measurable.comp_aemeasurable
      (measurable_sharedSum _ (w n) (hw n)).aemeasurable
  · intro δ κ η hδ hκ hη
    apply marginal_multiplier_approx b νB μ Q (fun n o v => blockPath Sum.inr (F n o v)) _ bootB hδ hκ hη
    intro n o
    exact (restrictBlock (B:=B) (A:=A) Sum.inr).continuous.measurable.comp_aemeasurable
      (measurable_sharedSum _ (w n) (hw n)).aemeasurable

end DRSelection.TwoClass
