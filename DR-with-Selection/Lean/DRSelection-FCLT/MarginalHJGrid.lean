import HJPortmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A marginal functional CLT already controls its ordinary reconstruction
error whenever the continuous reconstruction maps converge almost surely
on the limiting paths. The empirical process may be nonmeasurable. -/
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

theorem grid_error_of_marginal_hj {O E : Type*} [MeasurableSpace O]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure O) [IsProbabilityMeasure μ] (X : ℕ → O → E) (ν : ProbabilityMeasure E)
    (hj : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => g (X n o))) atTop
      (𝓝 (∫ z, g z ∂(ν : Measure E))))
    (J : ℕ → E → E) (hJ : ∀ m, Continuous (J m))
    (approx : ∀ᵐ z ∂(ν : Measure E), Tendsto (fun m => J m z) atTop (𝓝 z))
    {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, μ.real {o | δ ≤ dist (X n o) (J m (X n o))} < η := by
  let D m z := dist z (J m z)
  have dc m : Continuous (D m) := continuous_id.dist (hJ m)
  have lim : ∀ᵐ z ∂(ν : Measure E), Tendsto (fun m => D m z) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [approx] with z hz
    simpa only [dist_self] using (tendsto_const_nhds (x:=z)).dist hz
  have tm := (tendstoInMeasure_of_tendsto_ae (fun m => (dc m).aestronglyMeasurable) lim) δ hδ
  have tail : Tendsto (fun m => (ν : Measure E) {z | δ ≤ D m z}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,D] using tm
  filter_upwards [tail.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)] with m hm
  let F := {z | δ ≤ D m z}
  have closed : IsClosed F := isClosed_le continuous_const (dc m)
  have ls := OuterWeak.hj_limsup_closed (fun _ => (⟨μ,inferInstance⟩ : ProbabilityMeasure O)) X ν hj closed
  have ev := eventually_lt_of_limsup_lt (ls.trans_lt hm)
  filter_upwards [ev] with n hn
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn |>.trans_eq
    (ENNReal.toReal_ofReal hη.le)

end DRSelection.TwoClass
