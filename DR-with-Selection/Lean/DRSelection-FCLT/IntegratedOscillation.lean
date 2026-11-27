import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining

/-- A pathwise eventual conditional probability bound controls the joint law
of signs and data. A strict slack between the conditional and joint tolerances
absorbs the probability of the exceptional data paths at each sample size. -/
theorem joint_bound_of_conditional_eventually {O : Type*} [MeasurableSpace O]
    (μ : Measure O) [IsProbabilityMeasure μ] {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (E : (n : ℕ) → Set (V n × O)) (hm : ∀ n, MeasurableSet (E n))
    {β α : ℝ} (hβ : 0 ≤ β) (hα : β < α)
    (bound : ∀ᵐ d ∂μ, ∀ᶠ n in atTop, (Q n).real {v | (v,d) ∈ E n} ≤ β) :
    ∀ᶠ n in atTop, ((Q n).prod μ).real (E n) < α := by
  let p := fun n (d : O) => (Q n).real {v | (v,d) ∈ E n}
  let r := fun n (d : O) => max (p n d-β) 0
  have pm (n) : Measurable (p n) := (measurable_measure_prodMk_right (μ:=Q n) (hm n)).ennreal_toReal
  have rm (n) : Measurable (r n) := ((pm n).sub measurable_const).max measurable_const
  have rb (n d) : ‖r n d‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by have : p n d ≤ 1 := measureReal_le_one; linarith) zero_le_one
  have conv : Tendsto (fun n => ∫ d, r n d ∂μ) atTop (𝓝 0) := by
    have lim : ∀ᵐ d ∂μ, Tendsto (fun n => r n d) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [bound] with d hd
      apply tendsto_congr' _ |>.mpr tendsto_const_nhds
      filter_upwards [hd] with n hn
      exact max_eq_right (sub_nonpos.mpr hn)
    simpa using tendsto_integral_of_dominated_convergence (F:=r) (f:=fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) (fun n => (rm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (rb n)) lim
  have joint (n) : ((Q n).prod μ).real (E n) = ∫ d, p n d ∂μ := by
    change (((Q n).prod μ) (E n)).toReal = ∫ d, ((Q n) ((fun v => (v,d)) ⁻¹' E n)).toReal ∂μ
    rw [integral_toReal (measurable_measure_prodMk_right (hm n)).aemeasurable
      (ae_of_all _ (fun _ => measure_lt_top _ _)), Measure.prod_apply_symm (hm n)]
  filter_upwards [conv.eventually (gt_mem_nhds (sub_pos.mpr hα))] with n hn
  rw [joint]
  have pr : Integrable (p n) μ := (integrable_const (1:ℝ)).mono' (pm n).aestronglyMeasurable
    (ae_of_all _ fun d => by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have rr : Integrable (r n) μ := (integrable_const (1:ℝ)).mono' (rm n).aestronglyMeasurable
    (ae_of_all _ (rb n))
  have hb := integral_mono (μ:=μ) pr ((integrable_const β).add rr)
    (fun d => show p n d ≤ β + r n d by dsimp [r]; linarith [le_max_left (p n d-β) 0])
  change (∫ d, p n d ∂μ) ≤ ∫ d, β + r n d ∂μ at hb
  rw [integral_add (integrable_const _) rr,integral_const,measureReal_univ_eq_one,one_smul] at hb
  linarith

end DRSelection.FCLT.Chaining
