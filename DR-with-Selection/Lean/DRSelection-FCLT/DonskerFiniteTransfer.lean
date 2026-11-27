import DonskerUnionDelta
import DonskerNetTangent
import FiniteFittedCLT

/-! Transfer the joint score and covariate process to finite-dimensional
fitted coefficients and the same empirical covariate process. -/
open Set MeasureTheory ProbabilityTheory Filter
open DRSelection.Model DRSelection.HadamardDelta DRSelection.Bootstrap DRSelection.Fit DRSelection.TwoClass
open scoped BoundedContinuousFunction Topology ENNReal
noncomputable section
namespace DRSelection.FiniteThreshold

variable {O I F : Type*} [MeasurableSpace O] [TopologicalSpace I]
  [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)] {d : ℕ}
  [MeasurableSpace (Vec d × (I →ᵇ ℝ))] [BorelSpace (Vec d × (I →ᵇ ℝ))]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- In the finite-threshold model every coefficient direction is admissible.
The covariate tangent consists of paths uniformly continuous in its population
semimetric. Only the coefficient coordinate has a fitted-score remainder. -/
theorem finite_fitted_joint_delta (μ : ProbabilityMeasure O)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (X : ℕ → O → Vec d × (I →ᵇ ℝ)) (Z : ∀ n, O → V n → Vec d × (I →ᵇ ℝ))
    (ν : ProbabilityMeasure (Vec d × (I →ᵇ ℝ)))
    (ordinary : ∀ h : (Vec d × (I →ᵇ ℝ)) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o))) atTop
      (𝓝 (∫ z, h z ∂(ν : Measure _))))
    (mult : VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o => lawGap (Q n) (Z n o) ν))
    (mz : ∀ n o, Measurable (Z n o)) (H : Vec d →L[ℝ] Vec d)
    (fit : ℕ → O → Vec d) (draw : ∀ n, O → V n → Vec d)
    (rep : ∀ ε > 0, Tendsto (fun n => (μ : Measure O) {o | ε ≤ dist (H (X n o).1) (fit n o)}) atTop (𝓝 0))
    (repB : ∀ ε > 0, VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o =>
      (Q n).real {v | ε < dist (draw n o v) (H (Z n o v).1)}))
    (mb : ∀ n o, Measurable (fun v => (draw n o v, (Z n o v).2))) (ρ : I → I → ℝ)
    (tang : TightIn (ν.map continuous_snd.measurable.aemeasurable) (uniformIndexPaths ρ))
    (f : Vec d × (I →ᵇ ℝ) → F) (mf : Measurable f) (x : Vec d × (I →ᵇ ℝ))
    {D : Set (Vec d × (I →ᵇ ℝ))} {L : (Vec d × (I →ᵇ ℝ)) →L[ℝ] F}
    (deriv : HasTangentialDeriv f D (univ ×ˢ uniformIndexPaths ρ) x L) :
    let t := fun n : ℕ => (Real.sqrt n)⁻¹
    let fitted := fun n o => (fit n o, (X n o).2)
    let bootstrap := fun n o v => (draw n o v, (Z n o v).2)
    let J := H.prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ))
    Tendsto (fun n => (μ : Measure O) {o | x+t n • fitted n o ∉ D}) atTop (𝓝 0) →
    let γ := ((ν : Measure _).map J).map L
    (∀ h : F →ᵇ ℝ,
      Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (fitted n o)))) atTop (𝓝 (∫ z, h z ∂γ)) ∧
      Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (fitted n o)))) atTop (𝓝 (∫ z, h z ∂γ))) ∧
    (VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o => (Q n).real
      {v | x + t n • fitted n o + t n • bootstrap n o v ∉ D}) →
    VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o =>
      lawGap (Q n) (fun v => change f (x+t n • fitted n o) (t n) (bootstrap n o v)) γ)) := by
  intro t fitted bootstrap J dom γ
  let T : Set (Vec d × (I →ᵇ ℝ)) := univ ×ˢ uniformIndexPaths ρ
  have h1 : TightIn (ν.map continuous_fst.measurable.aemeasurable) (univ : Set (Vec d)) := by
    let M := ν.map continuous_fst.measurable.aemeasurable
    intro η hη
    have ht : IsTightMeasureSet {(M : Measure (Vec d))} := isTightMeasureSet_singleton
    obtain ⟨τ,hτ,hτη⟩ := exists_between hη
    obtain ⟨K,hK,b⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht τ hτ
    refine ⟨K,hK,subset_univ _,?_⟩
    exact (b (M : Measure (Vec d)) (mem_singleton _)).trans_lt hτη
  have htgt : TightIn (ν.map J.continuous.measurable.aemeasurable) T :=
    tightIn_product_image ν J J.continuous univ (uniformIndexPaths ρ) T h1 tang (fun _ hw => ⟨mem_univ _,hw.2⟩)
  have hAdd : ∀ u ∈ T, ∀ v ∈ T, u+v ∈ T := by
    intro u hu v hv
    refine ⟨mem_univ _,?_⟩
    intro ε he
    obtain ⟨a,ha,ba⟩ := hu.2 (ε/2) (half_pos he)
    obtain ⟨b,hb,bb⟩ := hv.2 (ε/2) (half_pos he)
    refine ⟨min a b, lt_min ha hb, fun i j h => ?_⟩
    exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add (ba i j (h.trans_le (min_le_left _ _)))
      (bb i j (h.trans_le (min_le_right _ _)))).trans_eq (add_halves ε))
  have ht : Tendsto t atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
      simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact tendsto_inv_atTop_zero.comp h
  have hp : ∀ᶠ n in atTop, 0 < t n := (eventually_gt_atTop (0:ℕ)).mono
    (fun n hn => inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  have my (n o) : AEMeasurable (fun v => change f (x+t n • fitted n o) (t n) (bootstrap n o v)) (Q n) := by
    let a := x + t n • fitted n o
    have hc : Continuous (fun z : Vec d × (I →ᵇ ℝ) => a + t n • z) := by fun_prop
    exact ((continuous_const_smul (t n)⁻¹).measurable.comp
      ((continuous_sub_right (f a)).measurable.comp (mf.comp (hc.measurable.comp (mb n o))))).aemeasurable
  have hJ (h : (Vec d × (I →ᵇ ℝ)) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper μ (fun o => h (J (X n o))))
      atTop (𝓝 (∫ z, h z ∂(ν : Measure _).map J)) := by
    rw [integral_map J.continuous.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact ordinary (h.compContinuous ⟨J,J.continuous⟩)
  have close (δ : ℝ) (hd : 0 < δ) : Tendsto (fun n => (μ : Measure O)
      {o | δ ≤ dist (J (X n o)) (fitted n o)}) atTop (𝓝 0) := by
    change Tendsto (fun n => (μ : Measure O) {o | δ ≤ max (dist (H (X n o).1) (fit n o))
      (dist (X n o).2 (X n o).2)}) atTop (𝓝 0)
    simpa only [dist_self,max_eq_left dist_nonneg] using rep δ hd
  have wFit (h : (Vec d × (I →ᵇ ℝ)) →ᵇ ℝ) := (OuterWeak.hj_converging_together (fun _ => μ)
    (fun n o => J (X n o)) fitted (ν.map J.continuous.measurable.aemeasurable) hJ close h).1
  refine ⟨fun h => hj_delta_method (fun _ => μ) fitted (μ:=ν.map J.continuous.measurable.aemeasurable)
    deriv ht hp wFit htgt dom h, fun domB => ?_⟩
  exact (fitted_union_delta μ Q X Z ν ordinary mult (fun n o => (mz n o).aemeasurable)
    (H.comp (ContinuousLinearMap.fst ℝ (Vec d) (I →ᵇ ℝ))) (ContinuousLinearMap.snd ℝ _ _)
    fit draw rep repB deriv hAdd ht hp htgt (fun n o => (mb n o).aemeasurable) my dom domB).2

end DRSelection.FiniteThreshold
