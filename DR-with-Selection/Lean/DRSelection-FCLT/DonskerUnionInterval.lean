import DonskerFittedUnion

/-! The interval score class satisfies both marginal limit theorems in the
selection model. Thus adjoining an arbitrary covariate class requires
empirical-process input only for that covariate class. -/

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.JointScore DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.GaussianDyadic DRSelection.JointBootstrap DRSelection.OracleBootstrap
open DRSelection.ScoreCovariates DRSelection.IntervalDR
open scoped Topology ProbabilityTheory BoundedContinuousFunction

noncomputable section
namespace DRSelection.TwoClass
set_option maxHeartbeats 600000

/-- Regard the vector of bounded score curves as a single path indexed by
(coordinate, threshold). -/
noncomputable def flattenScores (d : ℕ) : (Fin d → Path) →L[ℝ] ((Fin d × Time) →ᵇ ℝ) := by
  let m : (Fin d → Path) →ₗ[ℝ] ((Fin d × Time) →ᵇ ℝ) := {
    toFun := fun z => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun i => z i.1 i.2) ‖z‖ (fun i => ((z i.1).norm_coe_le_norm i.2).trans (norm_le_pi_norm z i.1))
    map_add' := fun _ _ => by ext; rfl
    map_smul' := fun _ _ => by ext; rfl }
  apply m.mkContinuous 1
  intro z
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg z)).mpr
    (fun i => ((z i.1).norm_coe_le_norm i.2).trans (norm_le_pi_norm z i.1))

/-- Continuous score curves are recovered uniformly from their finite
threshold grids, jointly over the finitely many coefficient coordinates. -/
noncomputable def intervalScoreSupport (d : ℕ) :
    GridSupport (Fin d × Time) (Fin d → C(Interval,ℝ)) where
  size m := d * (32^m+1)
  point m j := ((unpack d m j).1,node m (unpack d m j).2)
  anchor m t := finProdFinEquiv (t.1, cell m t.2)
  view := fun z => flattenScores d (vectorEmbed d z)
  continuous_view := (flattenScores d).continuous.comp (vectorEmbed_continuous d)
  injective_view := by
    intro x y h
    funext j
    ext t
    exact congrArg (fun z : (Fin d × Time) →ᵇ ℝ => z (j,⟨t⟩)) h
  approx := by
    intro e
    have h := (flattenScores d).continuous.continuousAt.tendsto.comp (VectorIntervalGrid.target_grid_tendsto d e)
    apply h.congr'
    apply Eventually.of_forall
    intro m
    ext i
    change extend d m (read d m (vectorEmbed d e)) i.1 i.2 = _
    rw [project_apply]
    change (vectorEmbed d e i.1) (node m (cell m i.2)) =
      (vectorEmbed d e (unpack d m (finProdFinEquiv (i.1,cell m i.2))).1)
        (node m (unpack d m (finProdFinEquiv (i.1,cell m i.2))).2)
    simp [unpack]

private noncomputable def scoreBorel (d : ℕ) : MeasurableSpace ((Fin d × Time) →ᵇ ℝ) := borel _
attribute [local instance] scoreBorel
private noncomputable def scoreBorelSpace (d : ℕ) : BorelSpace ((Fin d × Time) →ᵇ ℝ) := ⟨rfl⟩
attribute [local instance] scoreBorelSpace

variable {Ω Z W I E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
    {r q k : ℕ} [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

/-- On the actual model sample, joint convergence requires only ordinary
covariate convergence and a conditional estimate of the covariate oscillations.
The score block supplies its two limits internally. -/
theorem interval_union_from_covariate_net (s : Design μ P κ r q k)
    (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
    (b : GridSupport I E) (νB : Measure E) [IsProbabilityMeasure νB]
    (m : Z → I →ᵇ ℝ) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P)
    (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let M := populationClass P m bounded
    (∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (empiricalClass s m M n o))) atTop
      (𝓝 (∫ e, h (b.view e) ∂νB))) →
    (∀ δ κ₀ η : ℝ, 0 < δ → 0 < κ₀ → 0 < η → ∀ᶠ h in atTop, ∀ᶠ n in atTop,
      (μ : Measure Ω).real {o | κ₀ < (Q n).real {v | ∃ i, δ < |multiplierClass s m (w n) o v i -
        multiplierClass s m (w n) o v (b.point h (b.anchor h i))|}} < η) →
    ∃ ν : ProbabilityMeasure (ClassState (r+q) I), IsTightMeasureSet {(ν : Measure (ClassState (r+q) I))} ∧
      (∃ Λ : ProbabilityMeasure (Fin (r+q) → C(Interval,ℝ)),
        (ν : Measure (ClassState (r+q) I)).map Prod.fst = (Λ : Measure (Fin (r+q) → C(Interval,ℝ))).map (vectorEmbed (r+q))) ∧
      (ν : Measure (ClassState (r+q) I)).map Prod.snd = νB.map b.view ∧
      (∀ h : ClassState (r+q) I →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => h (ordinaryPaths (P ⊗ₘ κ) G s.X n o,
          empiricalClass s m M n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n)
        (fun v => (oracleStack G s.X o (w n) v, multiplierClass s m (w n) o v)) (ν : Measure _)) := by
  intro M hjB bootB
  let d := r+q
  let g : (j : Fin d) → Coordinate d (Z × W) (P ⊗ₘ κ) := fun i => .score (G i)
  let a := intervalScoreSupport d
  let row := selectionClassRow G m
  let X := fun n o => packClass (ordinaryPaths (P ⊗ₘ κ) G s.X n o,empiricalClass s m M n o)
  let F := fun n o => sharedSum (fun i : Fin n => row (s.X i.val o)) (w n)
  have eqA (n : ℕ) (o : Ω) (v : V n) :
      blockPath Sum.inl (F n o v) = flattenScores d (oracleStack G s.X o (w n) v) := by
    ext i
    exact congrArg (fun z : ClassState d I => z.1 i.1 i.2) (shared_class_draw s G m (w n) o v)
  have eqB (n : ℕ) (o : Ω) (v : V n) : blockPath Sum.inr (F n o v) = multiplierClass s m (w n) o v := by
    exact congrArg Prod.snd (shared_class_draw s G m (w n) o v)
  obtain ⟨νA,_,_,hjA,bootA⟩ := common_fclt (μ : Measure Ω) (P ⊗ₘ κ) s.X s.measurableX s.iid s.law
    g Q w hw hi hN
  let νpath := νA.map (vectorEmbed_continuous d).measurable.aemeasurable
  have push := union_linear_image (μ : Measure Ω) Q (ordinaryPaths (P ⊗ₘ κ) G s.X)
    (fun n o => oracleStack G s.X o (w n)) νpath (flattenScores d) (fun h => (hjA h).1) bootA
  have mapA : (νpath : Measure (Fin d → Path)).map (flattenScores d) = (νA : Measure _).map a.view :=
    Measure.map_map (flattenScores d).continuous.measurable (vectorEmbed_continuous d).measurable
  rw [mapA] at push
  have restrictA (h : ((Fin d × Time) →ᵇ ℝ) →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (blockPath Sum.inl (X n o)))) atTop
        (𝓝 (∫ e, h (a.view e) ∂(νA : Measure _))) := by
    have p := push.1 h
    rw [integral_map a.continuous_view.measurable.aemeasurable h.continuous.aestronglyMeasurable] at p
    exact p
  have hA : VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n)
      (fun v => blockPath Sum.inl (F n o v)) ((νA : Measure _).map a.view)) := by
    have eq (n : ℕ) (o : Ω) : (fun v => blockPath Sum.inl (F n o v)) =
        (fun v => flattenScores d (oracleStack G s.X o (w n) v)) := funext (eqA n o)
    simp only [eq]
    exact push.2
  have restrictB (h : (I →ᵇ ℝ) →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (blockPath Sum.inr (X n o)))) atTop
        (𝓝 (∫ z, h (b.view z) ∂νB)) := by
    have eq (n : ℕ) (o : Ω) : blockPath Sum.inr (X n o) = empiricalClass s m M n o := by ext; rfl
    simp only [eq]
    exact hjB h
  let left := fun (n : ℕ) (o : Ω) (v : V n) => blockPath Sum.inl (F n o v)
  have mleft (n : ℕ) (o : Ω) : AEMeasurable (left n o) (Q n) := by
    have mf : Measurable (F n o) := measurable_sharedSum _ (w n) (hw n)
    exact ((restrictBlock (B:=I) (A:=Fin d × Time) Sum.inl).continuous.measurable.comp mf).aemeasurable
  have aux := marginal_multiplier_approx a (νA : Measure _) (μ : Measure Ω) Q left mleft
  have marginalScoreOsc (δ κ₀ η : ℝ) (hδ : 0 < δ) (hκ : 0 < κ₀) (hη : 0 < η) :
      ∀ᶠ h in atTop, ∀ᶠ n in atTop, (μ : Measure Ω).real {o | κ₀ < (Q n).real
        {v | blockError Sum.inl (a.point h) (a.anchor h) (F n o v) δ}} < η :=
    aux hA hδ hκ hη
  have c₀ := common_two_class_fclt (A:=Fin d × Time) (B:=I) a b (νA : Measure _) νB
    (μ : Measure Ω) (P ⊗ₘ κ) s.X s.measurableX s.iid s.law row
    (selection_class_row_measurable G m meas) (selection_class_row_lp G m lp) X
  have c₁ := c₀ (empirical_class_row s G m meas bounded)
  obtain ⟨ν,tight,_,hj,boot⟩ := c₁ restrictA restrictB
  have c₂ := boot Q w hw hi hN
  have oscB (δ κ₀ η : ℝ) (hδ : 0 < δ) (hκ : 0 < κ₀) (hη : 0 < η) :
      ∀ᶠ h in atTop, ∀ᶠ n in atTop, (μ : Measure Ω).real {o | κ₀ < (Q n).real
        {v | blockError Sum.inr (b.point h) (b.anchor h) (F n o v) δ}} < η := by
    have val (n : ℕ) (o : Ω) (v : V n) (i : I) : F n o v (.inr i) = multiplierClass s m (w n) o v i :=
      congrArg (fun z : I →ᵇ ℝ => z i) (eqB n o v)
    simpa only [blockError,val] using bootB δ κ₀ η hδ hκ hη
  have c₃ := c₂ marginalScoreOsc oscB
  let R := scoreAndCovariates d I
  let target : ProbabilityMeasure (ClassState d I) := ν.map R.continuous.measurable.aemeasurable
  have ht : IsTightMeasureSet {(target : Measure (ClassState d I))} := by
    simpa only [image_singleton] using tight.map (f:=R) R.continuous
  have both := fitted_class_limits_from_union s G m M Q w ν (fun h => (hj h).1) c₃
  have fst (h : (Fin d → Path) →ᵇ ℝ) := both.1 (h.compContinuous ⟨Prod.fst,continuous_fst⟩)
  have snd (h : (I →ᵇ ℝ) →ᵇ ℝ) := both.1 (h.compContinuous ⟨Prod.snd,continuous_snd⟩)
  refine ⟨target,ht,⟨νA,?_⟩,?_,both⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro h
    rw [integral_map continuous_fst.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (fst h) (hjA h).1
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro h
    rw [integral_map continuous_snd.measurable.aemeasurable h.continuous.aestronglyMeasurable,
      integral_map b.continuous_view.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (snd h) (hjB h)

end DRSelection.TwoClass
