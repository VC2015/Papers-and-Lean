import DonskerMultiplierBlock
import DonskerTailCover
import DonskerComparisonTail

/-! Ordinary Donsker limits suffice for their shared
Gaussian multiplier empirical processes. The construction uses the
canonical iid law for the Donsker assumption and transfers the result
to any realization with the specified iid sampling law. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.TwoClass DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {A B I O S : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    [MeasurableSpace S] [MeasurableSpace O]

/-- Under an ordinary Donsker limit, the empirically
centered Gaussian multiplier process is conditionally equicontinuous on
the grids approximating its tight limit. This includes nonmeasurable
suprema, with outer probabilities throughout. -/
theorem canonical_donsker_multiplier_approx (g : FiniteIndexNets I) (ν : ProbabilityMeasure g.approximable)
    (ix : I → A ⊕ B) (μ : Measure O) (P : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : S → PairPath A B) (center : PairPath A B)
    (hj : ∀ φ : (I →ᵇ ℝ) →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
        (fun z => φ (blockPath ix (canonicalSum G center n z)))) atTop
        (𝓝 (∫ z, φ (g.support.view z) ∂(ν : Measure _))))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i)) (hN : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1) :
    ∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real
      {o | κ < (Q n).real {v | blockError ix (g.point m) (g.anchor m) (sharedSum (fun i : Fin n => G (W i.val o)) (w n) v) δ}} < η := by
  let R := fun m s => residualBlock ix (g.point m) (g.anchor m) (G s-center)
  obtain ⟨M,mM,valid,small⟩ := exists_prefix_mean_covers_general P R
      (fun _ _ hd he => canonical_block_tails g ν ix P G center hj hd he)
  apply shared_net_of_raw μ Q w mw hN (fun n (i : Fin n) o => G (W i.val o)) center ix g.point g.anchor
  · intro δ η hd he
    have h := canonical_weak_pullback μ P (ν:Measure _) W mW iid law
      (fun n z => blockPath ix (canonicalSum G center n z)) g.support.view hj
    exact marginal_ordinary_approx g.support (ν:Measure _) μ
      (fun n o => blockPath ix (canonicalSum G center n (fun i => W i.val o))) h hd he
  · intro δ κ η hd hk he
    exact gaussian_conditional_oscillation_from_eventual_prefix_means_ae μ Q P W mW iid law w mw hN R M mM valid small hd hk he

end DRSelection.DonskerMultiplier
