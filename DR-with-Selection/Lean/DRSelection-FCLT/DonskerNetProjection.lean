import CommonTwoClassFCLT

/-! Evaluating an ordinary joint empirical-process limit at finitely many
indices gives the Gaussian law with the covariance of those same
coordinates on a single observation. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.Bootstrap DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

variable {A B S O : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace O] [MeasurableSpace S]
    [MeasurableSpace (A →ᵇ ℝ)] [BorelSpace (A →ᵇ ℝ)] [MeasurableSpace (B →ᵇ ℝ)] [BorelSpace (B →ᵇ ℝ)]

omit [DiscreteTopology A] [DiscreteTopology B] [MeasurableSpace (A →ᵇ ℝ)] [BorelSpace (A →ᵇ ℝ)]
    [MeasurableSpace (B →ᵇ ℝ)] [BorelSpace (B →ᵇ ℝ)] in
/-- Every mixed finite projection of an ordinary path limit equals the
Gaussian law of that vector of scores and covariate functions on a common row. -/
theorem joint_hj_finite_projection
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i) = P)
    (G : S → PairPath A B) (mg : ∀ t, Measurable (fun s => G s t)) (h2 : ∀ t, MemLp (fun s => G s t) 2 P)
    (X : ℕ → O → PairPath A B) (row : ∀ n o t, X n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G (W i.val o) t - ∫ s, G s t ∂P))
    (ν : ProbabilityMeasure (PairPath A B))
    (hj : ∀ h : PairPath A B →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o)))
      atTop (𝓝 (∫ z, h z ∂(ν : Measure _))))
    {k : ℕ} (t : Fin k → A ⊕ B) :
    (ν : Measure _).map (readGrid t) =
      (jointGridLaw P (fun j s => G s (t j)) (fun _ => mg _) (fun _ => h2 _) : Measure _) := by
  let K := readGrid t
  let ψ := fun j s => G s (t j)
  let Y := fun i => jointRow P ψ ∘ W i
  let hY := fun i => (measurable_jointRow P ψ (fun j => mg _)).comp (mw i)
  let laws := CLT.scaledGridLaw μ Y hY
  have clt : Tendsto laws atTop (𝓝 (jointGridLaw P ψ (fun _ => mg _) (fun _ => h2 _))) :=
    joint_grid_clt μ P W mw iid law _ _ _
  have mK : Continuous K := (readGrid_lipschitz t).continuous
  let target := ν.map mK.measurable.aemeasurable
  have second : Tendsto laws atTop (𝓝 target) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    let test := φ.compContinuous ⟨K,mK⟩
    have left n : (∫ y, φ y ∂(laws n : Measure _)) = OuterWeak.upper μ (fun o => test (X n o)) := by
      have mm := CLT.measurable_scaledGridSum Y hY n
      let F := fun o => φ (CLT.scaledGridSum Y n o)
      have same : (fun o => test (X n o)) = F :=
        funext fun o => congrArg φ (funext fun j => row n o (t j))
      have mF : Measurable F := φ.continuous.measurable.comp mm
      have iF : Integrable F μ := (integrable_const ‖φ‖).mono' mF.aestronglyMeasurable
        (ae_of_all _ fun o => φ.norm_coe_le_norm _)
      change (∫ z, φ z ∂μ.map (CLT.scaledGridSum Y n)) = _
      rw [integral_map mm.aemeasurable φ.continuous.aestronglyMeasurable,same]
      exact (OuterWeak.expectations_of_measurable μ F mF iF).1.symm
    have right : (∫ y, φ y ∂(target : Measure _)) = ∫ z, test z ∂(ν : Measure _) :=
      integral_map mK.measurable.aemeasurable φ.continuous.aestronglyMeasurable
    simpa only [left,right] using hj test
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique second clt)

end DRSelection.TwoClass
