import DonskerMultiplierGeneral
import DonskerNetProjection

/-! Ordinary Donsker limits on two classes suffice for their shared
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

variable [MeasurableSpace (A →ᵇ ℝ)] [BorelSpace (A →ᵇ ℝ)] [MeasurableSpace (B →ᵇ ℝ)] [BorelSpace (B →ᵇ ℝ)]

set_option maxHeartbeats 550000 in
/-- Two ordinary Donsker marginal limits imply the joint ordinary and
conditionally bootstrapped limit on their union. Tightness of the two
laws supplies the grids and their separable supports. The mixed Gaussian
finite-dimensional laws, determined by the original common observation,
include all cross-covariances. -/
theorem donsker_union_multiplier (μ : Measure O) (P : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] (W : ℕ → O → S) (mW : ∀ i, Measurable (W i))
    (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P) (G : S → PairPath A B)
    (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    (center : PairPath A B) (value : ∀ t, center t = ∫ s, G s t ∂P)
    (νA : ProbabilityMeasure (A →ᵇ ℝ)) (νB : ProbabilityMeasure (B →ᵇ ℝ))
    (tightA : IsTightMeasureSet {(νA:Measure (A →ᵇ ℝ))}) (tightB : IsTightMeasureSet {(νB:Measure (B →ᵇ ℝ))})
    (ordinaryA : ∀ φ : (A →ᵇ ℝ) →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
        (fun z => φ (blockPath Sum.inl (canonicalSum G center n z)))) atTop (𝓝 (∫ z, φ z ∂(νA : Measure _))))
    (ordinaryB : ∀ φ : (B →ᵇ ℝ) →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
        (fun z => φ (blockPath Sum.inr (canonicalSum G center n z)))) atTop (𝓝 (∫ z, φ z ∂(νB : Measure _)))) :
    let X := fun n (o : O) => canonicalSum G center n (fun i => W i.val o)
    ∃ ν : ProbabilityMeasure (PairPath A B), IsTightMeasureSet {(ν : Measure (PairPath A B))} ∧
      (∀ (k : ℕ) (t : Fin k → A ⊕ B), (ν : Measure _).map (readGrid t) =
        (jointGridLaw P (fun j s => G s (t j)) (fun _ => mg _) (fun _ => h2 _) : Measure _)) ∧
      (∀ φ : PairPath A B →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => φ (X n o))) atTop (𝓝 (∫ z, φ z ∂(ν : Measure _))) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => φ (X n o))) atTop (𝓝 (∫ z, φ z ∂(ν : Measure _)))) ∧
      ∀ {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
        (w : ∀ n, Fin n → V n → ℝ) (_ : ∀ n i, Measurable (w n i)) (_ : ∀ n, iIndepFun (w n) (Q n))
        (_ : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1),
        VanishesInOuterProbability (fun _ => μ) (fun n o =>
          lawGap (Q n) (sharedSum (fun i : Fin n => G (W i.val o)) (w n)) ν) := by
  intro X
  obtain ⟨a,ρa,ha⟩ := FiniteIndexNets.exists_of_tight_law (I:=A) (νA:Measure (A →ᵇ ℝ)) tightA
  obtain ⟨b,ρb,hb⟩ := FiniteIndexNets.exists_of_tight_law (I:=B) (νB:Measure (B →ᵇ ℝ)) tightB
  have canA (φ : (A →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun z => φ (blockPath Sum.inl (canonicalSum G center n z)))) atTop
      (𝓝 (∫ z, φ (a.support.view z) ∂(ρa:Measure _))) := by
    rw [← integral_map a.support.continuous_view.measurable.aemeasurable φ.continuous.aestronglyMeasurable,ha]
    exact ordinaryA φ
  have canB (φ : (B →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun z => φ (blockPath Sum.inr (canonicalSum G center n z)))) atTop
      (𝓝 (∫ z, φ (b.support.view z) ∂(ρb:Measure _))) := by
    rw [← integral_map b.support.continuous_view.measurable.aemeasurable φ.continuous.aestronglyMeasurable,hb]
    exact ordinaryB φ
  have left := canonical_weak_pullback μ P (ρa:Measure _) W mW iid law
    (fun n z => blockPath Sum.inl (canonicalSum G center n z)) a.support.view canA
  have right := canonical_weak_pullback μ P (ρb:Measure _) W mW iid law
    (fun n z => blockPath Sum.inr (canonicalSum G center n z)) b.support.view canB
  have row (n : ℕ) (o : O) (t : A ⊕ B) : X n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G (W i.val o) t - ∫ s, G s t ∂P) := by
    simp [X,canonicalSum,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,value]
  obtain ⟨ν,tight,_,both,mult⟩ := common_two_class_fclt a.support b.support (ρa:Measure _) (ρb:Measure _)
    μ P W mW iid law G mg h2 X row left right
  refine ⟨ν,tight,fun k t => joint_hj_finite_projection μ P W mW iid law G mg h2 X row ν (fun φ => (both φ).1) t,both,?_⟩
  intro V _ Q _ w hw hi hN
  exact mult Q w hw hi hN
    (canonical_donsker_multiplier_approx a ρa Sum.inl μ P W mW iid law G center canA Q w hw hN)
    (canonical_donsker_multiplier_approx b ρb Sum.inr μ P W mW iid law G center canB Q w hw hN)

end DRSelection.DonskerMultiplier
