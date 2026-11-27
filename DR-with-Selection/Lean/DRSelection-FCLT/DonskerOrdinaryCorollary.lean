import DonskerUnionCorollaries
import IidSymmetrization

/-! The ordinary corollary needs only the sampling law and the domain of
the original statistic. Conditional domain conditions enter exclusively
in the bootstrap theorem. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.GaussianDyadic DRSelection.JointBootstrap DRSelection.JointScore DRSelection.TwoStep
open DRSelection.IntervalDR DRSelection.TwoClass DRSelection.HadamardDelta DRSelection.Fit
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
variable {O U E F : Type*} [MeasurableSpace O]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Transfer the law of the common sample process to an estimator with a
linear approximation in outer probability. -/
theorem ordinary_linearized_limit (μ : ProbabilityMeasure O) (X : ℕ → O → U)
    (fitted : ℕ → O → E) (ν : ProbabilityMeasure U) (J : U →L[ℝ] E)
    (ordinary : ∀ h : U →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (X n o)))
      atTop (𝓝 (∫ z, h z ∂(ν : Measure U))))
    (rep : ∀ δ > 0, Tendsto (fun (n : ℕ) => (μ : Measure O) {o | δ ≤ dist (J (X n o)) (fitted n o)})
      atTop (𝓝 0)) (h : E →ᵇ ℝ) :
    let Ψ := ν.map J.continuous.measurable.aemeasurable
    Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (fitted n o))) atTop (𝓝 (∫ z, h z ∂(Ψ : Measure E))) ∧
    Tendsto (fun (n : ℕ) => OuterWeak.lower μ (fun o => h (fitted n o))) atTop (𝓝 (∫ z, h z ∂(Ψ : Measure E))) := by
  intro Ψ
  apply OuterWeak.hj_converging_together (fun _ => μ) (fun n o => J (X n o)) fitted Ψ _ rep h
  intro g
  rw [show (Ψ : Measure E) = (ν : Measure U).map J from rfl,
    integral_map J.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact ordinary (g.compContinuous ⟨J,J.continuous⟩)

/-- The root-n ordinary delta method, independent of the existence or
definition of any bootstrap procedure. -/
theorem ordinary_root_n_delta (μ : ProbabilityMeasure O) (fitted : ℕ → O → E) (ν : ProbabilityMeasure E)
    {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F}
    (deriv : HasTangentialDeriv f D T x L)
    (ordinary : ∀ h : E →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (fitted n o)))
      atTop (𝓝 (∫ z, h z ∂(ν : Measure E)))) (tight : TightIn ν T)
    (dom : Tendsto (fun (n : ℕ) => (μ : Measure O) {o | x+(Real.sqrt n)⁻¹ • fitted n o ∉ D}) atTop (𝓝 0))
    (h : F →ᵇ ℝ) :
    let target := (ν : Measure E).map L
    Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (change f x (Real.sqrt n)⁻¹ (fitted n o)))) atTop
      (𝓝 (∫ z, h z ∂target)) ∧
    Tendsto (fun (n : ℕ) => OuterWeak.lower μ (fun o => h (change f x (Real.sqrt n)⁻¹ (fitted n o)))) atTop
      (𝓝 (∫ z, h z ∂target)) := by
  have r : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact hj_delta_method (fun _ => μ) fitted (μ:=ν) deriv (tendsto_inv_atTop_zero.comp r)
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
    ordinary tight dom h

end DRSelection.TwoClass
namespace DRSelection.IntervalDR
set_option maxHeartbeats 800000
variable {Ω Z W I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ} [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

/-- The fitted interval coefficients and the empirical covariate operator
jointly have the population inverse-score image of the common process
limit. That image is tight on the tangent space of the manuscript. -/
theorem fitted_interval_donsker_ordinary_law (s : Design μ P κ r q k) (e : Estimator s)
    (m : Z → (I →ᵇ ℝ)) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (canonicalCovariateProcess m (populationClass P m bounded) n x)))
      atTop (𝓝 (∫ z, h z ∂(νB : Measure _))))
    :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      let M := populationClass P m bounded
      let X := fun n o => (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m M n o)
      let base := fun n o => (estimatedChange s e n o, empiricalClass s m M n o)
      let J := (embeddedMatrixOp (-(inversePathField H hn))).prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ))
      ∃ ν : ProbabilityMeasure (ClassState (r+q) I), IsTightMeasureSet {(ν : Measure (ClassState (r+q) I))} ∧
      (ν : Measure (ClassState (r+q) I)).map Prod.snd = (νB : Measure (I →ᵇ ℝ)) ∧
      (∀ h : ClassState (r+q) I →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (X n o)))
        atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      TightIn (ν.map J.continuous.measurable.aemeasurable)
        ((range (vectorEmbed (r+q))) ×ˢ uniformIndexPaths (fun i j => Real.sqrt (∫ z, (m z i-m z j)^2 ∂P))) ∧
      (∀ h : ClassState (r+q) I →ᵇ ℝ,
        Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (base n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _).map J)) ∧
        Tendsto (fun (n : ℕ) => OuterWeak.lower μ (fun o => h (base n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _).map J))) := by
  let Q := fun (n : ℕ) => Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let w := fun (n : ℕ) (i : Fin n) (z : Fin n → ℝ) => z i
  have mw (n : ℕ) (i : Fin n) : Measurable (w n i) := measurable_pi_apply i
  have wi (n : ℕ) : iIndepFun (w n) (Q n) := DRSelection.Empirical.iid_coordinate_independent _ _
  have wn (n : ℕ) (i : Fin n) : (Q n).map (w n i) = gaussianReal 0 1 :=
    DRSelection.Empirical.iid_coordinate_law _ _
  obtain ⟨G,H,hn,_,hG,hH,_,_,_,rep,_⟩ := fitted_interval_experiment s e Q w mw wi wn
  obtain ⟨ν,tight,⟨Λ,hΛ⟩,marginal,hX,_⟩ :=
    interval_union_from_donsker s G m meas lp bounded νB tightB Q w mw wi wn hj
  refine ⟨G,H,hn,hG,hH,?_⟩
  intro M X base J
  let d := fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P)
  let T := (range (vectorEmbed (r+q))) ×ˢ uniformIndexPaths d
  have t₁ : TightIn (ν.map continuous_fst.measurable.aemeasurable) (range (vectorEmbed (r+q))) := by
    have eq : ν.map continuous_fst.measurable.aemeasurable =
        Λ.map (vectorEmbed_continuous (r+q)).measurable.aemeasurable := ProbabilityMeasure.toMeasure_injective hΛ
    rw [eq]
    exact tightIn_vector_paths Λ isTightMeasureSet_singleton
  have t₂ : TightIn (ν.map continuous_snd.measurable.aemeasurable) (uniformIndexPaths d) := by
    have eq : ν.map continuous_snd.measurable.aemeasurable = νB := ProbabilityMeasure.toMeasure_injective marginal
    rw [eq]
    apply canonical_covariates_tightIn P m meas lp (canonicalCovariateProcess m M) _ νB tightB hj
    intro n x i
    simp only [canonicalCovariateProcess,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sub_apply,populationClass_apply,M,smul_eq_mul]
  have tangent : TightIn (ν.map J.continuous.measurable.aemeasurable) T := by
    apply tightIn_product_image ν J J.continuous (range (vectorEmbed (r+q))) (uniformIndexPaths d) T t₁ t₂
    rintro u ⟨⟨a,ha⟩,hu⟩
    refine ⟨⟨matrixPathMap (-(inversePathField H hn)) a,?_⟩,hu⟩
    change vectorEmbed (r+q) (matrixPathMap _ a) = embeddedMatrixOp _ u.1
    rw [←ha]
    exact (matrixPathMap_embed _ _).symm

  refine ⟨ν,tight,marginal,hX,tangent,?_⟩
  intro h
  apply ordinary_linearized_limit μ X base ν J hX _ h
  intro δ hδ
  have same (n : ℕ) (o : Ω) : dist (J (X n o)) (base n o) =
      dist (embeddedMatrixOp (-(inversePathField H hn)) (ordinaryPaths (P ⊗ₘ κ) G s.X n o))
        (estimatedChange s e n o) := by
    change max (dist _ _) (dist (empiricalClass s m M n o) (empiricalClass s m M n o)) = _
    rw [dist_self,max_eq_left dist_nonneg]
    rfl
  simpa only [same] using rep δ hδ

/-- Corollary D.1 in the interval model. Only the sampling-domain condition
is required for the functional. -/
theorem fitted_interval_donsker_ordinary (s : Design μ P κ r q k) (e : Estimator s)
    (m : Z → (I →ᵇ ℝ)) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (canonicalCovariateProcess m (populationClass P m bounded) n x)))
      atTop (𝓝 (∫ z, h z ∂(νB : Measure _))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : ClassState (r+q) I → F) {D : Set (ClassState (r+q) I)} {L : ClassState (r+q) I →L[ℝ] F}
    (deriv : HasTangentialDeriv f D
      ((range (vectorEmbed (r+q))) ×ˢ uniformIndexPaths (fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P)))
      (chartPaths s.truth,populationClass P m bounded) L) :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      let M := populationClass P m bounded
      let x : ClassState (r+q) I := (chartPaths s.truth,M)
      let base := fun n o => (estimatedChange s e n o, empiricalClass s m M n o)
      let J := (embeddedMatrixOp (-(inversePathField H hn))).prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ))
      ∃ ν : ProbabilityMeasure (ClassState (r+q) I),
      (∀ h : ClassState (r+q) I →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h
        (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m M n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      (Tendsto (fun (n : ℕ) => (μ : Measure Ω) {o | x+(Real.sqrt n)⁻¹ • base n o ∉ D}) atTop (𝓝 0) →
      let target := ((ν : Measure (ClassState (r+q) I)).map J).map L
      ∀ h : F →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (change f x (Real.sqrt n)⁻¹ (base n o))))
        atTop (𝓝 (∫ z, h z ∂target)) ∧
      Tendsto (fun (n : ℕ) => OuterWeak.lower μ (fun o => h (change f x (Real.sqrt n)⁻¹ (base n o))))
        atTop (𝓝 (∫ z, h z ∂target))) := by
  obtain ⟨G,H,hn,gTruth,hTruth,ν,_,_,hjX,tangent,ord⟩ :=
    fitted_interval_donsker_ordinary_law s e m meas lp bounded νB tightB hj
  refine ⟨G,H,hn,gTruth,hTruth,?_⟩
  intro M x base J
  refine ⟨ν,hjX,?_⟩
  intro dom target h
  exact ordinary_root_n_delta μ base (ν.map J.continuous.measurable.aemeasurable) deriv
    (fun φ => (ord φ).1) tangent dom h

end DRSelection.IntervalDR
