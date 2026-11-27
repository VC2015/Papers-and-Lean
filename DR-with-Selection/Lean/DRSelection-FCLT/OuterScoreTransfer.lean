import HJConvergingTogether
import StochasticZ
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Filter Set
open DRSelection.OuterWeak DRSelection.StochasticZ
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

/-- A process with a weak limit has a stochastically bounded supremum norm.
The process itself need not be measurable. -/
theorem hj_norm_outerBounded {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (P : ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (ν : ProbabilityMeasure E)
    (weak : ∀ g : E →ᵇ ℝ, Tendsto (fun n => upper P (fun w => g (X n w)))
      atTop (𝓝 (∫ z, g z ∂(ν : Measure E)))) :
    OuterBounded atTop (fun _ => (P : Measure Ω).toOuterMeasure) (fun p => ‖X p.1 p.2‖) := by
  intro α hα
  let F := fun n : ℕ => {z : E | (n:ℝ) ≤ ‖z‖}
  have closed (n) : IsClosed (F n) := isClosed_le continuous_const continuous_norm
  have hlim := tendsto_measure_iInter_atTop (μ := (ν : Measure E))
    (fun n => (closed n).measurableSet.nullMeasurableSet)
    (show Antitone F by
      intro n m h z hz
      exact (show (n:ℝ) ≤ (m:ℝ) by exact_mod_cast h).trans (show (m:ℝ) ≤ ‖z‖ from hz))
    ⟨0,measure_ne_top _ _⟩
  have he : (⋂ n, F n) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    exact (not_le_of_gt hn) (mem_iInter.mp hz n)
  rw [he,measure_empty] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const (ENNReal.coe_pos.mpr hα)).exists
  have hb := hj_limsup_closed (fun _ => P) X ν weak (closed n)
  refine ⟨n,Nat.cast_nonneg _,?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hb.trans_lt hn)] with r hr
  exact (measure_mono (μ := (P : Measure Ω)) (fun w (hw : (n:ℝ) < ‖X r w‖) => hw.le : {w | (n:ℝ)<‖X r w‖} ⊆ X r ⁻¹' F n)).trans hr.le

/-- Outer-filter convergence implies the setwise tail statement used by the
Hoffmann–Jørgensen perturbation theorem. -/
theorem outer_norm_tails {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → E)
    (hX : Tendsto (fun p : ℕ × Ω => X p.1 p.2)
      (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (P : Measure Ω) {w | δ ≤ ‖X n w‖}) atTop (𝓝 0) := by
  have h := (tendsto_outer_iff _ _ _ _).1 hX δ hδ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases he : ε = ⊤
  · simp [he]
  · have ht : 0 < ε.toNNReal := ENNReal.toNNReal_pos hε.ne' he
    simpa only [dist_zero_right,ENNReal.coe_toNNReal he] using h ε.toNNReal ht

/-- The linear image of an oracle HJ limit is the law of any statistic
whose asymptotic representation has a negligible remainder. -/
theorem hj_linear_representation {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F) (ν : ProbabilityMeasure E)
    (A : E →L[ℝ] F)
    (weak : ∀ g : E →ᵇ ℝ, Tendsto (fun n => upper P (fun w => g (X n w)))
      atTop (𝓝 (∫ z, g z ∂(ν : Measure E))))
    (rep : Tendsto (fun p : ℕ × Ω => Y p.1 p.2-A (X p.1 p.2))
      (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0))
    (g : F →ᵇ ℝ) :
    Tendsto (fun n => upper P (fun w => g (Y n w))) atTop (𝓝 (∫ z, g (A z) ∂(ν : Measure E))) ∧
    Tendsto (fun n => lower P (fun w => g (Y n w))) atTop (𝓝 (∫ z, g (A z) ∂(ν : Measure E))) := by
  let ν' := ν.map A.continuous.measurable.aemeasurable
  have eq (h : F →ᵇ ℝ) : (∫ z, h z ∂(ν' : Measure F)) = ∫ z, h (A z) ∂(ν : Measure E) :=
    integral_map A.continuous.measurable.aemeasurable h.continuous.aestronglyMeasurable
  rw [← eq]
  apply hj_converging_together (fun _ => P) (fun n w => A (X n w)) Y ν'
  · intro h
    rw [eq]
    exact weak (h.compContinuous ⟨A,A.continuous⟩)
  · intro δ hδ
    have hh := outer_norm_tails P (fun n w => Y n w - A (X n w)) rep hδ
    simpa only [dist_eq_norm,norm_sub_rev (A _)] using hh

end DRSelection.TwoStep
