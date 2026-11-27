import UniformScoreConsistency
import BracketULLN
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The measurable endpoints of finite brackets yield the uniform score LLN
in outer probability, even for a nonmeasurable supremum. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace DRSelection.FCLT.BracketULLN
open DRSelection.StochasticZ

private theorem endpoint_outer {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure S)
    (X : ℕ → Ω → S) (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (g : S → ℝ) (hm : Measurable g) (hg : Integrable g P) :
    Tendsto (fun p : ℕ × Ω => average X g p.1 p.2)
      (outerFilter atTop (fun _ => μ.toOuterMeasure)) (𝓝 (∫ x, g x ∂P)) := by
  have hav (n) : AEStronglyMeasurable (average X g n) μ := by
    unfold average
    exact (((Finset.range n).aemeasurable_sum
      (fun i _ => hm.comp_aemeasurable (hiid i).aemeasurable_fst)).div_const _).aestronglyMeasurable
  have hp := tendstoInMeasure_of_tendsto_ae hav (endpoint_slln μ P X hindep hiid law g hm hg)
  rw [tendsto_outer_iff]
  intro ε hε δ hδ
  exact (hp ε hε).eventually_le_const (ENNReal.coe_pos.mpr hδ)

/-- The finite L² bracket assumption used in the threshold-score strong law
also controls the outer probability of a uniform empirical score discrepancy. -/
theorem uniform_outer_of_finite_L2_bracketing {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (law : IdentDistrib (X 0) id μ P)
    (F : T → S → ℝ) (hmF : ∀ t, Measurable (F t))
    (brackets : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ lo hi : Fin N → S → ℝ,
      (∀ j, Measurable (lo j) ∧ Integrable (lo j) P) ∧
      (∀ j, Measurable (hi j) ∧ Integrable (hi j) P) ∧
      (∀ t, ∃ j, ∀ x, lo j x ≤ F t x ∧ F t x ≤ hi j x) ∧
      (∀ j, Integrable (fun x => (hi j x - lo j x)^2) P ∧
        (∫ x, (hi j x - lo j x)^2 ∂P) ≤ δ^2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p in outerFilter atTop (fun _ => μ.toOuterMeasure),
      ∀ t, |average X (F t) p.1 p.2 - ∫ x, F t x ∂P| < ε := by
  have hIF := (uniform_strong_law_of_finite_L2_bracketing μ P X hindep hiid law F hmF brackets).1
  intro ε hε
  have hδ : 0 < ε/3 := by linarith
  obtain ⟨N,lo,hi,hlo,hhi,hcover,hwidth⟩ := brackets (ε/3) hδ
  have close (g : Fin N → S → ℝ) (hg : ∀ j, Measurable (g j) ∧ Integrable (g j) P) :
      ∀ᶠ p in outerFilter atTop (fun _ => μ.toOuterMeasure),
        ∀ j, |average X (g j) p.1 p.2 - ∫ x, g j x ∂P| < ε/3 := by
    apply Filter.eventually_all.mpr
    intro j
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (endpoint_outer μ P X hindep hiid law _ (hg j).1 (hg j).2) _ hδ
  filter_upwards [close lo hlo,close hi hhi] with p hl hh t
  obtain ⟨j,hj⟩ := hcover t
  have mono {a b : S → ℝ} (hle : ∀ w, a w ≤ b w) : average X a p.1 p.2 ≤ average X b p.1 p.2 :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hle _)) (Nat.cast_nonneg _)
  have h₁ := mono (fun w => (hj w).1)
  have h₂ := mono (fun w => (hj w).2)
  have h₃ := integral_mono (hlo j).2 (hIF t) (fun w => (hj w).1)
  have h₄ := integral_mono (hIF t) (hhi j).2 (fun w => (hj w).2)
  have s := mean_width_le_of_sq P ((hhi j).1.sub (hlo j).1) (hwidth j).1 hδ.le (hwidth j).2
  rw [integral_sub (hhi j).2 (hlo j).2] at s
  rcases abs_lt.mp (hl j) with ⟨a,b⟩
  rcases abs_lt.mp (hh j) with ⟨c,d⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end DRSelection.FCLT.BracketULLN
