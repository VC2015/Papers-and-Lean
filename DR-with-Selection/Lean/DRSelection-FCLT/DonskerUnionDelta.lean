import CommonTwoClassFCLT
import HJConditionalDelta
import HJDelta

/-! The two delta-method corollaries use the same limiting bridge for the
score and covariate classes. The inverse score Jacobian acts on the first
block. The second block passes unchanged through this linearization. -/

open Set Filter MeasureTheory
open DRSelection.Bootstrap DRSelection.HadamardDelta
open scoped Topology BoundedContinuousFunction

noncomputable section
namespace DRSelection.TwoClass

variable {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace I]
    [DiscreteTopology I]

/-- Restriction to coordinates of either class is a continuous linear map in
the uniform norm, including for an uncountable class. -/
noncomputable def restrictBlock (ix : I → A ⊕ B) : PairPath A B →L[ℝ] (I →ᵇ ℝ) := by
  let m : PairPath A B →ₗ[ℝ] (I →ᵇ ℝ) := {
    toFun := blockPath ix
    map_add' := fun _ _ => by ext; rfl
    map_smul' := fun _ _ => by ext; rfl }
  apply m.mkContinuous 1
  intro z
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg z)).mpr (fun i => z.norm_coe_le_norm (ix i))

/-- Transfer the joint Donsker limits to a functional of a fitted coefficient
and the empirical covariate operator. The latter is evaluated on the very
same process as the score, so only the coefficient needs remainder bounds. -/
theorem fitted_union_delta
    {O : Type*} [MeasurableSpace O] (μ : ProbabilityMeasure O)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)]
    {U E C F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [MeasurableSpace (E × C)] [BorelSpace (E × C)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (X : ℕ → O → U) (Z : ∀ n, O → V n → U) (ν : ProbabilityMeasure U)
    (ordinary : ∀ h : U →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o)))
      atTop (𝓝 (∫ z, h z ∂(ν : Measure U))))
    (multiplier : VanishesInOuterProbability (fun _ => (μ : Measure O))
      (fun n o => lawGap (Q n) (Z n o) (ν : Measure U)))
    (mZ : ∀ n o, AEMeasurable (Z n o) (Q n))
    (H : U →L[ℝ] E) (cov : U →L[ℝ] C)
    (fit : ℕ → O → E) (draw : ∀ n, O → V n → E)
    (rep : ∀ δ > 0, Tendsto (fun n => (μ : Measure O) {o | δ ≤ dist (H (X n o)) (fit n o)}) atTop (𝓝 0))
    (repB : ∀ δ > 0, VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o =>
      (Q n).real {v | δ < dist (draw n o v) (H (Z n o v))}))
    {f : E × C → F} {D T : Set (E × C)} {x : E × C} {L : (E × C) →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D T x L) (addT : ∀ u ∈ T, ∀ v ∈ T, u + v ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n) :
    let J := H.prod cov
    let target := ν.map J.continuous.measurable.aemeasurable
    let base := fun n (o : O) => (fit n o, cov (X n o))
    let boot := fun n (o : O) (v : V n) => (draw n o v, cov (Z n o v))
    TightIn target T →
    (∀ n o, AEMeasurable (boot n o) (Q n)) →
    (∀ n o, AEMeasurable (fun v => change f (x + t n • base n o) (t n) (boot n o v)) (Q n)) →
    Tendsto (fun n => (μ : Measure O) {o | x + t n • base n o ∉ D}) atTop (𝓝 0) →
    VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o =>
      (Q n).real {v | (x + t n • base n o) + t n • boot n o v ∉ D}) →
    (∀ h : F →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o)))) atTop
        (𝓝 (∫ y, h y ∂(target : Measure (E × C)).map L)) ∧
      Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o)))) atTop
        (𝓝 (∫ y, h y ∂(target : Measure (E × C)).map L))) ∧
    VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o => lawGap (Q n)
      (fun v => change f (x + t n • base n o) (t n) (boot n o v)) ((target : Measure (E × C)).map L)) := by
  intro J target base boot tight mB mY dom domB
  have linear (h : (E × C) →ᵇ ℝ) :
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (J (X n o)))) atTop
        (𝓝 (∫ y, h y ∂(target : Measure (E × C)))) := by
    rw [show (target : Measure (E × C)) = (ν : Measure U).map J from rfl,
      integral_map J.continuous.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact ordinary (h.compContinuous ⟨J,J.continuous⟩)
  have close (δ : ℝ) (hδ : 0 < δ) : Tendsto
      (fun n => (μ : Measure O) {o | δ ≤ dist (J (X n o)) (base n o)}) atTop (𝓝 0) := by
    simpa only [J,base,ContinuousLinearMap.prod_apply,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using rep δ hδ
  have closeB (δ : ℝ) (hδ : 0 < δ) : VanishesInOuterProbability (fun _ => (μ : Measure O))
      (fun n o => (Q n).real {v | δ < dist (boot n o v) (J (Z n o v))}) := by
    simpa only [J,boot,ContinuousLinearMap.prod_apply,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using repB δ hδ
  have joint (h : (E × C) →ᵇ ℝ) := (OuterWeak.hj_converging_together (fun _ => μ)
    (fun n o => J (X n o)) base target linear close h).1
  have jointB := conditional_delta_transfer (A:=fun _ => O) (fun _ => (μ : Measure O)) Q
    (ν : Measure U) J Z boot mZ mB multiplier closeB
  refine ⟨fun h => hj_delta_method (fun _ => μ) base (μ:=target) deriv ht hp joint tight dom h,?_⟩
  apply hj_conditional_delta_method (fun _ => (μ : Measure O)) Q base boot target target deriv addT ht hp joint
    tight tight mB jointB _ domB mY
  simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp dom

end DRSelection.TwoClass
