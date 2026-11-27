import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Ghost-sample symmetrization for countable families of empirical increments. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace DRSelection.Empirical

variable {Ω T : Type*} [MeasurableSpace Ω] [Countable T]

/-- A large element of a countable family remains large after subtracting an
independent ghost value with conditional probability at least one half. Only a
per-index bound on the ghost is required, so the ghost index can be selected
from the first sample without a measurable selection theorem. -/
theorem ghost_symmetrization_small_ball (P : Measure Ω) [IsProbabilityMeasure P]
    (G : T → Ω → ℝ) (hm : ∀ t, Measurable (G t)) (ε : ℝ)
    (half : ∀ t, 1/2 ≤ P.real {w | |G t w| < ε/2}) :
    P.real {w | ∃ t, ε ≤ |G t w|} ≤
      2 * (P.prod P).real {z | ∃ t, ε/2 < |G t z.1 - G t z.2|} := by
  classical
  let A : Set Ω := {w | ∃ t, ε ≤ |G t w|}
  let B : Set (Ω × Ω) := {z | ∃ t, ε/2 < |G t z.1 - G t z.2|}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ t, {w | ε ≤ |G t w|} from setOf_exists _]
    exact MeasurableSet.iUnion (fun t => measurableSet_le measurable_const (hm t).norm)
  have hB : MeasurableSet B := by
    rw [show B = ⋃ t, {z | ε/2 < |G t z.1 - G t z.2|} from setOf_exists _]
    exact MeasurableSet.iUnion (fun t => measurableSet_lt measurable_const
      (((hm t).comp measurable_fst).sub ((hm t).comp measurable_snd)).norm)
  have point (x : Ω) : A.indicator (fun _ => (1/2:ℝ)) x ≤ P.real (Prod.mk x ⁻¹' B) := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      obtain ⟨t,ht⟩ := hx
      refine (half t).trans (measureReal_mono ?_)
      intro y hy
      refine ⟨t,?_⟩
      have ha := abs_add_le (G t x - G t y) (G t y)
      rw [sub_add_cancel] at ha
      change |G t y| < ε/2 at hy
      linarith
    · rw [indicator_of_not_mem hx]
      exact measureReal_nonneg
  have hle := integral_mono (μ := P) ((integrable_const _).indicator hA)
    (Measure.integrable_measure_prodMk_left hB (measure_ne_top _ _)) point
  have hj : (∫ x, P.real (Prod.mk x ⁻¹' B) ∂P) = (P.prod P).real B := by
    change (∫ x, (P (Prod.mk x ⁻¹' B)).toReal ∂P) = ((P.prod P) B).toReal
    rw [integral_toReal (measurable_measure_prodMk_left hB).aemeasurable (ae_of_all _ (fun x => measure_lt_top _ _)),
      Measure.prod_apply hB]
  rw [hj,integral_indicator_const _ hA,smul_eq_mul] at hle
  change P.real A ≤ 2 * (P.prod P).real B
  linarith

/-- For centered increments the small-ball condition follows from Chebyshev
when every variance is at most ε²/8. -/
theorem ghost_symmetrization_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (G : T → Ω → ℝ) (hm : ∀ t, Measurable (G t)) (hL : ∀ t, MemLp (G t) 2 P)
    (hmean : ∀ t, ∫ w, G t w ∂P = 0) {ε : ℝ} (hε : 0 < ε)
    (hvar : ∀ t, variance (G t) P ≤ ε^2/8) :
    P.real {w | ∃ t, ε ≤ |G t w|} ≤
      2 * (P.prod P).real {z | ∃ t, ε/2 < |G t z.1 - G t z.2|} := by
  apply ghost_symmetrization_small_ball P G hm ε
  intro t
  have he := meas_ge_le_variance_div_sq (hL t) (half_pos hε)
  rw [hmean t] at he
  simp only [sub_zero] at he
  have hb : P.real {w | ε/2 ≤ |G t w|} ≤ (1/2:ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h
    exact h.trans ((div_le_iff₀ (sq_pos_of_pos (half_pos hε))).mpr (by nlinarith [hvar t]))
  have hc : {w | |G t w| < ε/2} = {w | ε/2 ≤ |G t w|}ᶜ := by ext w; simp
  have hset : MeasurableSet {w | ε/2 ≤ |G t w|} := measurableSet_le measurable_const (hm t).norm
  rw [hc,measureReal_compl hset, measureReal_univ_eq_one]
  linarith

end DRSelection.Empirical
