import MarginalClassCLT
import BLCompactNeighborhood

/-! Conditional convergence in the bounded-Lipschitz metric controls the
oscillation between points of a finite net. Only the multiplier section at
fixed data must be measurable. The data process may be nonmeasurable. -/

open Filter Set MeasureTheory
open DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

/-- If nonexpansive reconstructions approximate the limiting paths almost
surely, then the conditional probability of a reconstruction error exceeding
any fixed tolerance vanishes in outer data probability as the grid is refined. -/
theorem grid_error_of_conditional_law {O S E : Type*} [MeasurableSpace O]
    [MeasurableSpace S] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (μ : Measure O) [IsProbabilityMeasure μ]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (ν : Measure S) [IsProbabilityMeasure ν] (view : S → E) (mv : Measurable view)
    (X : ∀ n, O → V n → E) (mX : ∀ n o, AEMeasurable (X n o) (Q n))
    (boot : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (X n o) (ν.map view)))
    (J : ℕ → E → E) (hJ : ∀ m, LipschitzWith 1 (J m))
    (approx : ∀ᵐ z ∂ν, Tendsto (fun m => J m (view z)) atTop (𝓝 (view z)))
    {δ κ η : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | κ < (Q n).real {v | δ < dist (X n o v) (J m (X n o v))}} < η := by
  let D m (x : E) := dist x (J m x)
  have dc m : Continuous (D m) := continuous_id.dist (hJ m).continuous
  have lim : ∀ᵐ z ∂ν, Tendsto (fun m => D m (view z)) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [approx] with z hz
    simpa only [D,dist_self] using (tendsto_const_nhds (x:=view z)).dist hz
  have tm := (tendstoInMeasure_of_tendsto_ae
    (fun m => ((dc m).measurable.comp mv).aestronglyMeasurable) lim) (δ/2) (half_pos hδ)
  have tail : Tendsto (fun m => ν {z | δ/2 ≤ D m (view z)}) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Pi.zero_apply,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,D] using tm
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; linarith
  let c := min r 1
  have hc : 0 < c := lt_min hr zero_lt_one
  haveI : IsProbabilityMeasure (ν.map view) := isProbabilityMeasure_map mv.aemeasurable
  filter_upwards [tail.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hκ))] with m hm
  let K := {x : E | D m x ≤ δ/2}
  have hK : IsClosed K := isClosed_le (dc m) continuous_const
  have hmass : (ν.map view).real Kᶜ ≤ κ/2 := by
    rw [Measure.real,Measure.map_apply mv hK.measurableSet.compl]
    apply ENNReal.toReal_le_of_le_ofReal (half_pos hκ).le
    exact (measure_mono (show view ⁻¹' Kᶜ ⊆ {z | δ/2 ≤ D m (view z)} from
      fun z hz => le_of_not_ge (show ¬D m (view z) ≤ δ/2 from hz))).trans hm.le
  filter_upwards [(boot (c*(κ/2)) (mul_pos hc (half_pos hκ))).eventually_lt_const hη] with n hn
  refine lt_of_le_of_lt (measureReal_mono (μ:=μ) ?_) hn
  intro o ho
  have inc : {v | δ < D m (X n o v)} ⊆ {v | X n o v ∉ Metric.thickening r K} := by
    intro v hv hvnear
    obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hvnear
    have hdist := (hJ m).dist_le_mul z (X n o v)
    simp only [NNReal.coe_one,one_mul] at hdist
    have tri := dist_triangle (X n o v) z (J m (X n o v))
    have tri' := dist_triangle z (J m z) (J m (X n o v))
    change δ < dist (X n o v) (J m (X n o v)) at hv
    change dist z (J m z) ≤ δ/2 at hz
    rw [dist_comm (X n o v) z] at tri
    change dist (X n o v) z < δ/4 at hd
    rw [dist_comm (X n o v) z] at hd
    linarith
  have clip := HadamardDelta.bl_neighborhood_bound (Q n) (X n o) (mX n o) (ν.map view) hK hr
  have lower := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=Q n) inc) hc.le).trans clip
  have upper := mul_le_mul_of_nonneg_left hmass hc.le
  have strict := mul_lt_mul_of_pos_left (show κ < (Q n).real {v | δ < D m (X n o v)} from ho) hc
  change c*(κ/2) < lawGap (Q n) (X n o) (ν.map view)
  change c*_ ≤ c*_+_ at lower
  linarith

/-- The blockwise bound used by the joint multiplier theorem follows from
the conditional marginal CLT with its ordinary limit law. -/
theorem marginal_multiplier_approx {I E O : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)] [MeasurableSpace O]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (a : GridSupport I E) (ν : Measure E) [IsProbabilityMeasure ν]
    (μ : Measure O) [IsProbabilityMeasure μ]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (X : ∀ n, O → V n → I →ᵇ ℝ) (mX : ∀ n o, AEMeasurable (X n o) (Q n))
    (boot : VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (X n o) (ν.map a.view)))
    {δ κ η : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | κ < (Q n).real {z | ∃ i, δ < |X n o z i - X n o z (a.point m (a.anchor m i))|}} < η := by
  let J m := extendGrid (a.anchor m) ∘ readGrid (a.point m)
  have hJ m : LipschitzWith 1 (J m) := by
    simpa using (extendGrid_lipschitz (a.anchor m)).comp (readGrid_lipschitz (a.point m))
  have h := grid_error_of_conditional_law μ Q ν a.view a.continuous_view.measurable X mX boot
    J hJ (ae_of_all _ a.approx) hδ hκ hη
  simpa only [J,Function.comp_apply,grid_error_exceeds_iff _ _ _ hδ.le] using h

end DRSelection.TwoClass
