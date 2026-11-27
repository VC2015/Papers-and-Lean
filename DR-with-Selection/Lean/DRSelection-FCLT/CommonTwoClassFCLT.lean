import MarginalClassCLT
import TwoClassBootstrap

/-! Separate ordinary marginal functional central limit theorems identify
both path supports and their finite-dimensional limits. A common Gaussian
grid sampler supplies the cross-covariances. Conditional multiplier
convergence uses separate multiplier approximation bounds on the two
classes in addition to these ordinary marginal results. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.JointScore DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

variable {A B S O : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
variable [MeasurableSpace S] [MeasurableSpace O]

/-- Restrict a bounded process on the disjoint union to one index class. -/
noncomputable def blockPath {I : Type*} [TopologicalSpace I] [DiscreteTopology I] (ix : I → A ⊕ B) (z : PairPath A B) : I →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => z (ix i)) ‖z‖ (fun _ => z.norm_coe_le_norm _)

variable {EA EB : Type*} [MetricSpace EA] [CompleteSpace EA] [SecondCountableTopology EA]
    [MeasurableSpace EA] [BorelSpace EA] [MetricSpace EB] [CompleteSpace EB] [SecondCountableTopology EB]
    [MeasurableSpace EB] [BorelSpace EB]

/-- Form the joint empirical limit from the two marginal HJ limits, and
obtain the same conditional limit for shared Gaussian weights if each
marginal multiplier process has vanishing grid error in outer probability. -/
theorem common_two_class_fclt (a : GridSupport A EA) (b : GridSupport B EB)
    (νA : Measure EA) [IsProbabilityMeasure νA] (νB : Measure EB) [IsProbabilityMeasure νB]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : S → PairPath A B) (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    (X : ℕ → O → PairPath A B) (row : ∀ n o t, X n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G (W i.val o) t - ∫ s, G s t ∂P))
    (hjA : ∀ φ : (A →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => φ (blockPath Sum.inl (X n o)))) atTop
      (𝓝 (∫ z, φ (a.view z) ∂νA)))
    (hjB : ∀ φ : (B →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => φ (blockPath Sum.inr (X n o)))) atTop
      (𝓝 (∫ z, φ (b.view z) ∂νB))) :
    ∃ ν : ProbabilityMeasure (PairPath A B), IsTightMeasureSet {(ν : Measure (PairPath A B))} ∧
      (∀ m, (ν : Measure (PairPath A B)).map (readGrid (joinPoint (a.point m) (b.point m))) =
        (jointGridLaw P (fun j s => G s (joinPoint (a.point m) (b.point m) j)) (fun _ => mg _) (fun _ => h2 _) : Measure _)) ∧
      (∀ φ : PairPath A B →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => φ (X n o))) atTop (𝓝 (∫ z, φ z ∂(ν : Measure _))) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => φ (X n o))) atTop (𝓝 (∫ z, φ z ∂(ν : Measure _)))) ∧
      ∀ {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
        (w : ∀ n, Fin n → V n → ℝ) (_ : ∀ n i, Measurable (w n i)) (_ : ∀ n, iIndepFun (w n) (Q n))
        (_ : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1),
        let F := fun (n : ℕ) (o : O) => sharedSum (fun i : Fin n => G (W i.val o)) (w n)
        (∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
          μ.real {o | κ < (Q n).real {z | blockError Sum.inl (a.point m) (a.anchor m) (F n o z) δ}} < η) →
        (∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
          μ.real {o | κ < (Q n).real {z | blockError Sum.inr (b.point m) (b.anchor m) (F n o z) δ}} < η) →
        VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (F n o) ν) := by
  let XA := fun n o => blockPath Sum.inl (X n o)
  let XB := fun n o => blockPath Sum.inr (X n o)
  have gridA := marginal_grid_law a νA μ P W mw iid law (fun t s => G s (.inl t))
    (fun t => mg _) (fun t => h2 _) XA (fun n o t => row n o (.inl t)) hjA
  have gridB := marginal_grid_law b νB μ P W mw iid law (fun t s => G s (.inr t))
    (fun t => mg _) (fun t => h2 _) XB (fun n o t => row n o (.inr t)) hjB
  obtain ⟨ν,tight,matchGrid,νleft,νright⟩ := coupled_path_target a b P (fun t s => G s t) mg h2 νA νB gridA gridB
  refine ⟨ν,tight,matchGrid,?_,?_⟩
  · exact ordinary_two_class_hj μ P W mw iid law (fun t s => G s t) mg h2 X row a.size b.size a.point b.point
      a.anchor b.anchor ν matchGrid νleft νright
      (fun _ _ hδ hη => marginal_ordinary_approx a νA μ XA hjA hδ hη)
      (fun _ _ hδ hη => marginal_ordinary_approx b νB μ XB hjB hδ hη)
  · intro V _ Q _ w hw hi hN
    exact conditional_two_class μ P W mw iid law G mg h2 Q w hw hi hN a.size b.size a.point b.point a.anchor b.anchor ν
      matchGrid νleft νright

end DRSelection.TwoClass
