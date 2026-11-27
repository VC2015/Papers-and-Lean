import DonskerUnionCanonical
import DonskerNetCanonical
import DonskerNetProjection

/-! Both delta-method conclusions for the fitted selection likelihood are
derived from the ordinary Donsker property of the covariate class on its
canonical iid sample. The tangent directions of that class are uniformly
continuous in the population L² semimetric. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.GaussianDyadic DRSelection.JointBootstrap DRSelection.JointScore DRSelection.TwoStep
open DRSelection.IntervalDR DRSelection.TwoClass DRSelection.HadamardDelta DRSelection.Fit
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR
set_option maxHeartbeats 800000

variable {Ω Z W I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ} [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

omit [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)] in
/-- The coordinates of the joint limit in the corollaries may be selected
in any order, mixing fitted-score indices and covariate indices. Their
joint Gaussian law is computed from the same observed data row. -/
theorem fitted_donsker_mixed_grid_law (s : Design μ P κ r q k)
    (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ)) (m : Z → I →ᵇ ℝ)
    (meas : ∀ i, Measurable (fun z => m z i)) (lp : ∀ i, MemLp (fun z => m z i) 2 P)
    (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (ν : ProbabilityMeasure (ClassState (r+q) I))
    (hj : ∀ h : ClassState (r+q) I →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (ordinaryPaths (P ⊗ₘ κ) G s.X n o,
        empiricalClass s m (populationClass P m bounded) n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _))))
    {a : ℕ} (points : Fin a → (Fin (r+q) × Time) ⊕ I) :
    ((ν : Measure (ClassState (r+q) I)).map packClass).map (readGrid points) =
      (jointGridLaw (P ⊗ₘ κ) (fun j z => selectionClassRow G m z (points j))
        (fun j => selection_class_row_measurable G m meas (points j))
        (fun j => selection_class_row_lp G m lp (points j)) : Measure _) := by
  let Y := fun n o => (ordinaryPaths (P ⊗ₘ κ) G s.X n o,empiricalClass s m (populationClass P m bounded) n o)
  have con : Continuous (packClass (d:=r+q) (I:=I)) := by
    apply (LipschitzWith.mk_one ?_).continuous
    intro x y
    apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    rintro (⟨j,t⟩|i)
    · exact (BoundedContinuousFunction.dist_coe_le_dist t).trans
        ((dist_le_pi_dist x.1 y.1 j).trans (le_max_left _ _))
    · exact (BoundedContinuousFunction.dist_coe_le_dist i).trans (le_max_right _ _)
  let target := ν.map con.measurable.aemeasurable
  have law (h : PairPath (Fin (r+q) × Time) I →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (packClass (Y n o)))) atTop
        (𝓝 (∫ z, h z ∂(target : Measure _))) := by
    rw [show (target : Measure (PairPath (Fin (r+q) × Time) I)) = (ν : Measure (ClassState (r+q) I)).map packClass from rfl,
      integral_map con.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact hj (h.compContinuous ⟨packClass,con⟩)
  exact joint_hj_finite_projection (μ : Measure Ω) (P ⊗ₘ κ) s.X s.measurableX s.iid s.law
    (selectionClassRow G m) (selection_class_row_measurable G m meas) (selection_class_row_lp G m lp)
    (fun n o => packClass (Y n o)) (empirical_class_row s G m meas bounded) target law points

/-- Supplemental Corollaries D.1 and D.2 for the fitted interval coefficients
and a Donsker class of covariate functions. The population covariate operator,
the empirical measure, and its signed multiplier perturbation all live in the
same uniform space. Both functional limits are the image of one joint law
under the inverse-score linearization and the Hadamard derivative. -/
theorem fitted_interval_donsker_delta (s : Design μ P κ r q k) (e : Estimator s)
    (m : Z → (I →ᵇ ℝ)) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (canonicalCovariateProcess m (populationClass P m bounded) n x)))
      atTop (𝓝 (∫ z, h z ∂(νB : Measure _))))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : ClassState (r+q) I → F) (mf : Measurable f)
    {D : Set (ClassState (r+q) I)} {L : ClassState (r+q) I →L[ℝ] F}
    (deriv : HasTangentialDeriv f D
      ((range (vectorEmbed (r+q))) ×ˢ (uniformIndexPaths (fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P))))
      (chartPaths s.truth,populationClass P m bounded) L) :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      let M := populationClass P m bounded
      let x : ClassState (r+q) I := (chartPaths s.truth,M)
      let t := fun n : ℕ => (Real.sqrt n)⁻¹
      let X := fun n o => (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m M n o)
      let ZB := fun n o v => (oracleStack G s.X o (w n) v, multiplierClass s m (w n) o v)
      let base := fun n o => (estimatedChange s e n o, empiricalClass s m M n o)
      let B := fun n o v => (multiplierChange s e (w n) o v, multiplierClass s m (w n) o v)
      let J := (embeddedMatrixOp (-(inversePathField H hn))).prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ))
      ∃ ν : ProbabilityMeasure (ClassState (r+q) I), IsTightMeasureSet {(ν : Measure (ClassState (r+q) I))} ∧
      (ν : Measure (ClassState (r+q) I)).map Prod.snd = (νB : Measure (I →ᵇ ℝ)) ∧
      (∀ h : ClassState (r+q) I →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o)))
        atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n) (ZB n o) (ν : Measure _)) ∧
      (Tendsto (fun n => (μ : Measure Ω) {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => (Q n).real
        {v | x+t n • base n o+t n • B n o v ∉ D}) →
      let target := ((ν : Measure (ClassState (r+q) I)).map J).map L
      (∀ h : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target)) ∧ Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o =>
        lawGap (Q n) (fun v => change f (x+t n • base n o) (t n) (B n o v)) target)) := by
  let M := populationClass P m bounded
  let d := fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P)
  let T := (range (vectorEmbed (r+q))) ×ˢ uniformIndexPaths d
  have addT : ∀ u ∈ T, ∀ v ∈ T, u+v ∈ T := by
    rintro u ⟨⟨a,ha⟩,hu⟩ v ⟨⟨b,hb⟩,hv⟩
    refine ⟨⟨a+b,?_⟩,?_⟩
    · change vectorEmbed (r+q) (a+b) = u.1 + v.1
      rw [←ha,←hb]; rfl
    · intro ε hε
      obtain ⟨δ,hδ,bu⟩ := hu (ε/2) (half_pos hε)
      obtain ⟨η,hη,bv⟩ := hv (ε/2) (half_pos hε)
      refine ⟨min δ η,lt_min hδ hη,fun i j ij => ?_⟩
      exact (dist_add_add_le _ _ _ _).trans_lt
        ((add_lt_add (bu i j (lt_of_lt_of_le ij (min_le_left _ _)))
          (bv i j (lt_of_lt_of_le ij (min_le_right _ _)))).trans_eq (add_halves ε))
  obtain ⟨G,H,hn,gTruth,hTruth,transfer⟩ := fitted_interval_class_delta s e m
    bounded Q w mw wi wn f mf deriv addT
  obtain ⟨ν,tight,⟨Λ,hΛ⟩,marginal,hX,hZ⟩ :=
    interval_union_from_donsker s G m meas lp bounded νB tightB Q w mw wi wn hj
  refine ⟨G,H,hn,gTruth,hTruth,?_⟩
  intro M₀ x t X ZB base B J
  refine ⟨ν,tight,marginal,hX,hZ,?_⟩
  intro dom domB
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
  exact transfer ν hX hZ tangent dom domB

end DRSelection.IntervalDR
