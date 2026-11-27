import DonskerUnionDelta
import IntervalMomentDelta

/-! Fitted interval coefficients together with the empirical covariate
operator on a possibly infinite class. Each observation contributes one
bounded row indexed by the class. Rows need only be measurable coordinate
by coordinate for the empirical-process input. The multiplier sections
are measurable in the uniform norm because the weights are finite-dimensional.
-/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.JointScore DRSelection.JointBootstrap DRSelection.TwoStep DRSelection.Fit
open DRSelection.OracleBootstrap DRSelection.HadamardDelta DRSelection.Bootstrap
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

variable {Ω Z W I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  [TopologicalSpace I] [DiscreteTopology I]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ}

/-- The ordinary and weighted covariate increments, in the same uniform
space whether the class is finite or infinite. -/
noncomputable def empiricalClass (s : Design μ P κ r q k) (m : Z → (I →ᵇ ℝ)) (mean : I →ᵇ ℝ)
    (n : ℕ) (o : Ω) : I →ᵇ ℝ :=
  (Real.sqrt n)⁻¹ • ∑ i : Fin n, (m (s.X i.val o).1 - mean)

noncomputable def multiplierClass (s : Design μ P κ r q k) (m : Z → (I →ᵇ ℝ))
    {n : ℕ} {V : Type*} (w : Fin n → V → ℝ) (o : Ω) (v : V) : I →ᵇ ℝ :=
  ∑ i : Fin n, (Real.sqrt n * (n:ℝ)⁻¹ * (w i v - (n:ℝ)⁻¹ * ∑ j, w j v)) • m (s.X i.val o).1

/-- The population operator is well-defined provided its coordinate
expectations are uniformly bounded. -/
noncomputable def populationClass (P : Measure Z) (m : Z → (I →ᵇ ℝ))
    (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C) : I →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => ∫ z, m z i ∂P)
    bounded.choose bounded.choose_spec

theorem populationClass_apply (P : Measure Z) (m : Z → (I →ᵇ ℝ)) (bounded) (i : I) :
    populationClass P m bounded i = ∫ z, m z i ∂P := rfl

omit [DiscreteTopology I] in
/-- At each index the moving base is exactly the empirical covariate operator. -/
theorem empiricalClass_argument (s : Design μ P κ r q k) (m : Z → (I →ᵇ ℝ)) (mean : I →ᵇ ℝ)
    {n : ℕ} (hn : 0<n) (o : Ω) (j : I) :
    (mean + (Real.sqrt n)⁻¹ • empiricalClass s m mean n o) j =
      (∑ i : Fin n, m (s.X i.val o).1 j) / (n:ℝ) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt n * Real.sqrt n = (n:ℝ) := Real.mul_self_sqrt hp.le
  simp only [empiricalClass,BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,
    BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.sub_apply,smul_eq_mul]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_assoc,←mul_inv_rev,hsq]
  field_simp [hp.ne']
  ring

omit [DiscreteTopology I] in
/-- The moving-base perturbation evaluates each covariate function with its
signed weight 1 plus its centered Gaussian multiplier. -/
theorem signedClass_argument (s : Design μ P κ r q k) (m : Z → (I →ᵇ ℝ)) (mean : I →ᵇ ℝ)
    {n : ℕ} (hn : 0<n) {V : Type*} (w : Fin n → V → ℝ) (o : Ω) (v : V) (j : I) :
    (mean + (Real.sqrt n)⁻¹ • empiricalClass s m mean n o +
      (Real.sqrt n)⁻¹ • multiplierClass s m w o v) j =
      (∑ i : Fin n, (1 + (w i v - (n:ℝ)⁻¹ * ∑ h, w h v)) * m (s.X i.val o).1 j) / (n:ℝ) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := (Real.sqrt_pos.mpr hp).ne'
  rw [BoundedContinuousFunction.add_apply, empiricalClass_argument s m mean hn]
  simp only [multiplierClass,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,smul_eq_mul]
  simp only [div_eq_inv_mul,Finset.mul_sum,add_mul,one_mul,Finset.sum_add_distrib]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hs]
  ring

abbrev ClassState (d : ℕ) (I : Type*) [TopologicalSpace I] := (Fin d → Path) × (I →ᵇ ℝ)

variable [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

/-- Apply the common raw process law to the two-step estimates in the
paper. Only the joint empirical-process limits are supplied: the feasible
fit, its conditional linearization and all multiplier-section measurability
are obtained from the selection design. -/
theorem fitted_interval_class_delta (s : Design μ P κ r q k) (e : Estimator s)
    (m : Z → (I →ᵇ ℝ)) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : ClassState (r+q) I → F) (mf : Measurable f)
    {D T : Set (ClassState (r+q) I)} {L : ClassState (r+q) I →L[ℝ] F}
    (deriv : HasTangentialDeriv f D T (chartPaths s.truth, populationClass P m bounded) L)
    (addT : ∀ u ∈ T, ∀ v ∈ T, u+v ∈ T) :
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
      ∀ ν : ProbabilityMeasure (ClassState (r+q) I),
      (∀ h : ClassState (r+q) I →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o)))
        atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) →
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n) (ZB n o) (ν : Measure _)) →
      TightIn (ν.map J.continuous.measurable.aemeasurable) T →
      Tendsto (fun n => (μ : Measure Ω) {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => (Q n).real
        {v | x+t n • base n o+t n • B n o v ∉ D}) →
      let target := ((ν : Measure (ClassState (r+q) I)).map J).map L
      (∀ h : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target)) ∧ Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o =>
        lawGap (Q n) (fun v => change f (x+t n • base n o) (t n) (B n o v)) target) := by
  obtain ⟨G,H,hn,_,hG,hH,_,_,_,rep,repB⟩ := fitted_interval_experiment s e Q w mw wi wn
  refine ⟨G,H,hn,hG,hH,?_⟩
  intro M x t X ZB base B J ν ordinary multiplier tight dom domB
  have time : Tendsto t atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
      simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact tendsto_inv_atTop_zero.comp hs
  have positive : ∀ᶠ n in atTop, 0<t n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h))
  have measSections (n : ℕ) (o : Ω) : Measurable (ZB n o) ∧ Measurable (B n o) := by
    let v := fun i (z : Fin n → ℝ) => z i
    have cc : Continuous (fun z => multiplierClass s m v o z) := by
      unfold multiplierClass v
      fun_prop
    have row {l : ℕ} (a : Fin l → Fin n → Path) : Continuous (jointPathSum a v) := by
      unfold jointPathSum pathSum v
      fun_prop
    have co : Continuous (oracleStack G s.X o v) := row _
    have cf : Continuous (multiplierChange s e v o) :=
      (matrixPathMap _).continuous.comp (row _)
    exact ⟨(co.prodMk cc).measurable.comp (measurable_pi_lambda _ (mw n)),
      (cf.prodMk cc).measurable.comp (measurable_pi_lambda _ (mw n))⟩
  have mY (n : ℕ) (o : Ω) : AEMeasurable (fun v => change f (x+t n • base n o) (t n) (B n o v)) (Q n) := by
    let a := x+t n • base n o
    have hc : Continuous (fun z : ClassState (r+q) I => a+t n • z) := by fun_prop
    exact ((continuous_const_smul (t n)⁻¹).measurable.comp
      ((continuous_sub_right (f a)).measurable.comp (mf.comp (hc.measurable.comp (measSections n o).2)))).aemeasurable
  exact TwoClass.fitted_union_delta μ Q X ZB ν ordinary multiplier (fun n o => (measSections n o).1.aemeasurable)
    ((embeddedMatrixOp (-(inversePathField H hn))).comp (ContinuousLinearMap.fst ℝ _ _)) (ContinuousLinearMap.snd ℝ _ _)
    (estimatedChange s e) (fun n o => multiplierChange s e (w n) o) rep repB deriv addT time positive tight
    (fun n o => (measSections n o).2.aemeasurable) mY dom domB

end DRSelection.IntervalDR
