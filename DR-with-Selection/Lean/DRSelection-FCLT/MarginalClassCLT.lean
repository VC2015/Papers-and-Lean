import CoupledPathTarget

/-! The finite Gaussian marginals of a Donsker class can be identified
from its ordinary HJ limit by applying continuous finite evaluation
and the iid vector CLT to the same normalized scores. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.JointScore DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

variable {A E S O : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [MeasurableSpace O]
private noncomputable def measPath : MeasurableSpace (A →ᵇ ℝ) := borel _
attribute [local instance] measPath
private noncomputable def borelPath : BorelSpace (A →ᵇ ℝ) := ⟨rfl⟩
attribute [local instance] borelPath

theorem marginal_grid_law (a : GridSupport A E) (ν : Measure E) [IsProbabilityMeasure ν]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (G : A → S → ℝ) (mg : ∀ t, Measurable (G t)) (h2 : ∀ t, MemLp (G t) 2 P)
    (X : ℕ → O → (A →ᵇ ℝ)) (row : ∀ n o t, X n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (G t (W i.val o) - ∫ s, G t s ∂P))
    (hj : ∀ φ : (A →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => φ (X n o))) atTop
      (𝓝 (∫ e, φ (a.view e) ∂ν))) (k : ℕ) (t : Fin k → a.Label) :
    ν.map (fun e j => a.code e (t j)) =
      (jointGridLaw P (fun j => G (a.index (t j))) (fun _ => mg _) (fun _ => h2 _) : Measure _) := by
  let K := readGrid (fun j => a.index (t j))
  let ψ := fun j => G (a.index (t j))
  let Y := fun i => jointRow P ψ ∘ W i
  let hY := fun i => (measurable_jointRow P ψ fun j => mg _).comp (mw i)
  let laws := CLT.scaledGridLaw μ Y hY
  have clt : Tendsto laws atTop (𝓝 (jointGridLaw P ψ (fun _ => mg _) (fun _ => h2 _))) :=
    joint_grid_clt μ P W mw iid law _ _ _
  have mK : Continuous K := (readGrid_lipschitz _).continuous
  let T := K ∘ a.view
  have mT : Measurable T := (mK.comp a.continuous_view).measurable
  let ν' : ProbabilityMeasure (Fin k → ℝ) := ⟨ν.map T,isProbabilityMeasure_map mT.aemeasurable⟩
  have eq (n : ℕ) : K ∘ X n = CLT.scaledGridSum Y n := by funext o j; exact row _ _ _
  have marginal : Tendsto laws atTop (𝓝 ν') := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro φ
    let f := φ.compContinuous ⟨K,mK⟩
    have h := hj f
    have left (n : ℕ) : (∫ z, φ z ∂(laws n : Measure _)) = OuterWeak.upper μ (fun o => f (X n o)) := by
      have mm := CLT.measurable_scaledGridSum Y hY n
      change (∫ z, φ z ∂μ.map (CLT.scaledGridSum Y n)) = _
      rw [integral_map mm.aemeasurable φ.continuous.aestronglyMeasurable]
      let F := fun o => φ (CLT.scaledGridSum Y n o)
      have mF : Measurable F := φ.continuous.measurable.comp mm
      have iF : Integrable F μ := (integrable_const ‖φ‖).mono' mF.aestronglyMeasurable
        (ae_of_all _ fun o => φ.norm_coe_le_norm _)
      have same : (fun o => f (X n o)) = F := funext fun o => congrArg φ (congrFun (eq n) o)
      rw [same]
      exact (OuterWeak.expectations_of_measurable μ F mF iF).1.symm
    have right : (∫ z, φ z ∂(ν' : Measure _)) = ∫ e, f (a.view e) ∂ν :=
      integral_map mT.aemeasurable φ.continuous.aestronglyMeasurable
    simpa only [left,right] using h
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique marginal clt)

theorem marginal_ordinary_approx (a : GridSupport A E) (ν : Measure E) [IsProbabilityMeasure ν]
    (μ : Measure O) [IsProbabilityMeasure μ] (X : ℕ → O → (A →ᵇ ℝ))
    (hj : ∀ φ : (A →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => φ (X n o))) atTop
      (𝓝 (∫ e, φ (a.view e) ∂ν))) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, μ.real {o | ∃ x, δ < |X n o x - X n o (a.point m (a.anchor m x))|} < η := by
  let T : ProbabilityMeasure (A →ᵇ ℝ) := ⟨ν.map a.view,isProbabilityMeasure_map a.continuous_view.measurable.aemeasurable⟩
  have weak (φ : (A →ᵇ ℝ) →ᵇ ℝ) : Tendsto (fun n => OuterWeak.upper μ (fun o => φ (X n o))) atTop
      (𝓝 (∫ z, φ z ∂(T : Measure _))) := by
    have eq : (∫ z, φ z ∂(T : Measure _)) = ∫ e, φ (a.view e) ∂ν :=
      integral_map a.continuous_view.measurable.aemeasurable φ.continuous.aestronglyMeasurable
    rw [eq]
    exact hj φ
  let J m := extendGrid (a.anchor m) ∘ readGrid (a.point m)
  have cJ m : Continuous (J m) := (extendGrid_lipschitz _).continuous.comp (readGrid_lipschitz _).continuous
  have mApprox : MeasurableSet {z : A →ᵇ ℝ | Tendsto (fun m => J m z) atTop (𝓝 z)} := by
    have et : {z : A →ᵇ ℝ | Tendsto (fun m => J m z) atTop (𝓝 z)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, {z | m<N ∨ dist (J m z) z < 1/(k+1:ℝ)} := by
      ext z
      simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
      constructor
      · intro h k
        obtain ⟨N,hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h _ (by positivity : (0:ℝ)<1/(k+1:ℝ)))
        exact ⟨N,fun m => (lt_or_ge m N).imp id (hn m)⟩
      · intro h
        apply Metric.tendsto_atTop.mpr
        intro ε hε
        obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N,hn⟩ := h k
        exact ⟨N,fun m hm => ((hn m).resolve_left (not_lt.mpr hm)).trans hk⟩
    rw [et]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iUnion
    intro N
    apply MeasurableSet.iInter
    intro m
    by_cases h : m < N
    · simp [h]
    · simpa only [h,false_or] using (measurableSet_lt ((cJ m).dist continuous_id).measurable (measurable_const (a:=(1/(k+1:ℝ)))))
  have atTarget : ∀ᵐ z ∂(T:Measure _), Tendsto (fun m => J m z) atTop (𝓝 z) :=
    (ae_map_iff a.continuous_view.measurable.aemeasurable mApprox).mpr (ae_of_all _ a.approx)
  filter_upwards [grid_error_of_marginal_hj μ X T weak J cJ atTarget hδ hη] with m hm
  filter_upwards [hm] with n hn
  apply lt_of_le_of_lt (measureReal_mono (μ:=μ) ?_) hn
  intro o ho
  exact ((grid_error_exceeds_iff _ _ _ hδ.le).mpr ho).le

end DRSelection.TwoClass
