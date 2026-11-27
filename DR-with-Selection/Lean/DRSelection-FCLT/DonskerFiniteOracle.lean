import DonskerUnionCanonical
import FiniteScoreMultiplier

/-! For finite cutoffs, ordinary vector CLT applies to the score block.
The covariate block can still range over the full Donsker class. -/
open Set Filter MeasureTheory ProbabilityTheory Finset
open DRSelection.Bootstrap DRSelection.JointScore DRSelection.IntervalDR
open DRSelection.DonskerMultiplier DRSelection.CLT DRSelection.FiniteThreshold
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

private def finiteGridSupport (d : ℕ) : GridSupport (Fin d) (Fin d → ℝ) where
  size _ := d
  point _ := id
  anchor _ := id
  view := extendGrid id
  continuous_view := (extendGrid_lipschitz _).continuous
  injective_view := by intro u v h; exact funext (fun i => congrArg (fun z : Fin d →ᵇ ℝ => z i) h)
  approx := fun _ => tendsto_const_nhds

/-- Raw Gaussian weights centered across observations, acting on all
coordinates of a single bounded covariate row at once. -/
def classWeightDraw {I V : Type*} [TopologicalSpace I] {n : ℕ}
    (rows : Fin n → (I →ᵇ ℝ)) (w : Fin n → V → ℝ) (v : V) : I →ᵇ ℝ :=
  ∑ i, (Real.sqrt n * (n:ℝ)⁻¹ * (w i v - (n:ℝ)⁻¹ * ∑ j, w j v)) • rows i

variable {S O Z I : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace Z]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    {d : ℕ} [MeasurableSpace ((Fin d → ℝ) × (I →ᵇ ℝ))] [BorelSpace ((Fin d → ℝ) × (I →ᵇ ℝ))]

/-- Joint limit of the finite score vector and the empirical covariate
operator, with the identical limit for shared centered Gaussian multipliers.
The only empirical-process limit supplied is the ordinary covariate law. -/
theorem finite_score_donsker_union (μ : ProbabilityMeasure O) (P : Measure S) [IsProbabilityMeasure P]
    (X : ℕ → O → S) (mx : ∀ i, Measurable (X i)) (iid : iIndepFun X (μ : Measure O))
    (law : ∀ i, (μ : Measure O).map (X i)=P)
    (ψ : Fin d → S → ℝ) (mψ : ∀ i, Measurable (ψ i)) (lpψ : ∀ i, MemLp (ψ i) 2 P)
    (Pz : Measure Z) [IsProbabilityMeasure Pz] (proj : S → Z) (pres : MeasurePreserving proj P Pz)
    (m : Z → I →ᵇ ℝ) (hm : ∀ i, Measurable (fun z => m z i)) (lp : ∀ i, MemLp (fun z => m z i) 2 Pz)
    (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂Pz‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1) :
    let M := populationClass Pz m bounded
    (∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => Pz))
      (fun z => h (canonicalCovariateProcess m M n z))) atTop (𝓝 (∫ z, h z ∂(νB : Measure _)))) →
    ∃ ν : ProbabilityMeasure ((Fin d → ℝ) × (I →ᵇ ℝ)),
      IsTightMeasureSet {(ν : Measure ((Fin d → ℝ) × (I →ᵇ ℝ)))} ∧
      (ν : Measure ((Fin d → ℝ) × (I →ᵇ ℝ))).map Prod.snd = (νB : Measure _) ∧
      (∀ h : ((Fin d → ℝ) × (I →ᵇ ℝ)) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o =>
        h (scaledGridSum (fun i => jointRow P ψ ∘ X i) n o,
          canonicalCovariateProcess m M n (fun i => proj (X i.val o))))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o => lawGap (Q n) (fun v =>
        (finiteScoreDraw X (fun _ : Unit => ψ) () o (w n) v,
        classWeightDraw (fun i : Fin n => m (proj (X i.val o))) (w n) v)) (ν : Measure _)) := by
  intro M hj
  obtain ⟨b,ρ,lawρ⟩ := FiniteIndexNets.exists_of_tight_law (I:=I) (νB : Measure (I →ᵇ ℝ)) tightB
  let Zs := fun j => proj ∘ X j
  have mZ j : Measurable (Zs j) := pres.measurable.comp (mx j)
  have indepZ : iIndepFun Zs (μ : Measure O) := iid.comp (fun _ => proj) (fun _ => pres.measurable)
  have lawZ (i : ℕ) : (μ : Measure O).map (Zs i) = Pz := by
    rw [show (μ : Measure O).map (Zs i) = ((μ : Measure O).map (X i)).map proj
      from (Measure.map_map pres.measurable (mx i)).symm,law,pres.map_eq]
  let em := fun n (o : O) => canonicalCovariateProcess m M n (fun i => Zs i.val o)
  have obs (h : (I →ᵇ ℝ) →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (em n o))) atTop (𝓝 (∫ z, h z ∂(νB : Measure _))) :=
    iid_hj_from_canonical _ (μ : Measure O) _ (sample_preserves (μ : Measure O) Pz Zs mZ indepZ lawZ)
      (canonicalCovariateProcess m M) (νB : Measure _) hj h
  let rows := fun z : S => fuse (extendGrid id (fun j => ψ j z)) (m (proj z))
  let A := fun n o => scaledGridSum (fun i => jointRow P ψ ∘ X i) n o
  let U := fun n (o : O) => fuse (extendGrid id (A n o)) (em n o)
  let B := fun n (o : O) => sharedSum (fun i : Fin n => rows (X i.val o)) (w n)
  have mr (t : Fin d ⊕ I) : Measurable (fun z => rows z t) := by
    rcases t with j | i
    · exact mψ j
    · exact (hm i).comp pres.measurable
  have lr (t : Fin d ⊕ I) : MemLp (fun z => rows z t) 2 P := by
    rcases t with j | i
    · exact lpψ j
    · exact (lp i).comp_measurePreserving pres
  have row (n : ℕ) (o : O) (t : Fin d ⊕ I) : U n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (rows (X i.val o) t - ∫ s, rows s t ∂P) := by
    rcases t with j | i
    · rfl
    · change (em n o) i = (Real.sqrt n)⁻¹ * ∑ j : Fin n, (m (Zs j.val o) i - ∫ s, m (proj s) i ∂P)
      have eq := integral_map (μ:=P) pres.measurable.aemeasurable (hm i).aestronglyMeasurable
      rw [pres.map_eq] at eq
      simp only [em,canonicalCovariateProcess,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,
        BoundedContinuousFunction.sub_apply,M,populationClass_apply,eq,smul_eq_mul]
  let a := finiteGridSupport d
  let νA := jointGridLaw P ψ mψ lpψ
  have orA (h : (Fin d →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper μ (fun o => h (blockPath Sum.inl (U n o))))
      atTop (𝓝 (∫ z, h (a.view z) ∂(νA : Measure _))) := by
    let g := h.compContinuous ⟨a.view,a.continuous_view⟩
    have meas i := (measurable_jointRow P ψ mψ).comp (mx i)
    have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (joint_grid_clt (μ : Measure O) P X mx iid law ψ mψ lpψ) g
    have eq (n : ℕ) (o : O) : blockPath Sum.inl (U n o) = a.view (A n o) := by ext i; rfl
    simp only [eq]
    apply hh.congr
    intro n
    have mm := measurable_scaledGridSum (fun i => jointRow P ψ ∘ X i) meas n
    change (∫ z, g z ∂(μ : Measure O).map (A n)) = _
    rw [integral_map mm.aemeasurable g.continuous.aestronglyMeasurable]
    exact (OuterWeak.expectations_of_measurable _ _ (g.continuous.measurable.comp mm)
      ((integrable_const ‖g‖).mono' (g.continuous.measurable.comp mm).aestronglyMeasurable
      (ae_of_all _ fun o => g.norm_coe_le_norm _))).1.symm
  have orB (h : (I →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper μ (fun o => h (blockPath Sum.inr (U n o))))
      atTop (𝓝 (∫ z, h (b.support.view z) ∂(ρ : Measure _))) := by
    have eq (n : ℕ) (o : O) : blockPath Sum.inr (U n o) = em n o := by ext i; rfl
    rw [←integral_map b.support.continuous_view.measurable.aemeasurable h.continuous.aestronglyMeasurable,lawρ]
    simpa only [eq] using obs h
  obtain ⟨ν,tight,_,ord,boot⟩ := common_two_class_fclt a b.support (νA : Measure _) (ρ : Measure _)
    (μ : Measure O) P X mx iid law rows mr lr U row orA orB
  let J : PairPath (Fin d) I →L[ℝ] ((Fin d → ℝ) × (I →ᵇ ℝ)) :=
    (ContinuousLinearMap.pi (fun j : Fin d => BoundedContinuousFunction.evalCLM ℝ (.inl j : Fin d ⊕ I))).prod (restrictBlock Sum.inr)
  let F := fun z : Z => fuse (0 : Fin d →ᵇ ℝ) (m z)
  let c := fuse (0 : Fin d →ᵇ ℝ) M
  have chj (h : (I →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => Pz))
      (fun z => h (blockPath Sum.inr (canonicalSum F c n z)))) atTop (𝓝 (∫ z, h (b.support.view z) ∂(ρ:Measure _))) := by
    have eq (n : ℕ) (x : Fin n → Z) : blockPath Sum.inr (canonicalSum F c n x) = canonicalCovariateProcess m M n x := by
      ext i
      change canonicalSum F c n x (.inr i) = _
      simp only [canonicalSum,canonicalCovariateProcess,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,
        BoundedContinuousFunction.sub_apply]
      rfl
    rw [←integral_map b.support.continuous_view.measurable.aemeasurable h.continuous.aestronglyMeasurable,lawρ]
    simpa only [eq] using hj h
  have net := canonical_donsker_multiplier_approx b ρ Sum.inr (μ : Measure O) Pz Zs mZ indepZ lawZ F c chj Q w hw hN
  have noerr (n : ℕ) (o : O) (v : V n) (h : ℕ) (δ : ℝ) (hd : 0 < δ) :
      ¬blockError Sum.inl (a.point h) (a.anchor h) (B n o v) δ := by
    rintro ⟨i,ex⟩
    change δ < |B n o v (.inl i)-B n o v (.inl i)| at ex
    simp [not_lt_of_ge hd.le] at ex
  have eB (n : ℕ) (o : O) (v : V n) (i : I) :
      B n o v (.inr i) = sharedSum (fun j : Fin n => F (Zs j.val o)) (w n) v (.inr i) := by
    simp only [B,sharedSum,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]
    rfl
  have cb := boot Q w hw hi hN (fun δ κ η hd hk he => by
    filter_upwards with h
    filter_upwards with n
    change (μ : Measure O).real {o | κ < (Q n).real {v | blockError Sum.inl (a.point h) (a.anchor h) (B n o v) δ}} < η
    simp only [show ∀ o v, ¬blockError Sum.inl (a.point h) (a.anchor h) (B n o v) δ from fun o v => noerr n o v h δ hd,
      setOf_false,measureReal_empty,not_lt_of_ge hk.le,he]) (fun δ κ η hd hk he => by
      change ∀ᶠ h in atTop, ∀ᶠ n in atTop, (μ : Measure O).real {o | κ < (Q n).real {v | blockError Sum.inr (b.point h) (b.anchor h) (B n o v) δ}} < η
      simpa only [blockError,eB] using net δ κ η hd hk he)
  let target := ν.map J.continuous.measurable.aemeasurable
  have ttarget : IsTightMeasureSet {(target : Measure ((Fin d → ℝ) × (I →ᵇ ℝ)))} := by
    simpa only [Set.image_singleton] using tight.map (f:=J) J.continuous
  have Yeq (n : ℕ) (o : O) : J (U n o) = (A n o, em n o) := by apply Prod.ext <;> ext i <;> rfl
  have Beq (n : ℕ) (o : O) (v : V n) : J (B n o v) =
      (finiteScoreDraw X (fun _ : Unit => ψ) () o (w n) v, classWeightDraw (fun i : Fin n => m (Zs i.val o)) (w n) v) := by
    apply Prod.ext
    · funext j
      exact sharedSum_apply (fun i : Fin n => rows (X i.val o)) (w n) v (.inl j)
    · ext i
      change sharedSum (fun j : Fin n => rows (X j.val o)) (w n) v (.inr i) = _
      simp only [sharedSum,classWeightDraw,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]
      rfl
  have both := union_linear_image (μ : Measure O) Q U B ν J (fun h => (ord h).1) cb
  simp only [Yeq,Beq] at both
  refine ⟨target,ttarget,?_,both⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  rw [integral_map continuous_snd.measurable.aemeasurable h.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (both.1 (h.compContinuous ⟨Prod.snd,continuous_snd⟩)) (obs h)

end DRSelection.TwoClass
