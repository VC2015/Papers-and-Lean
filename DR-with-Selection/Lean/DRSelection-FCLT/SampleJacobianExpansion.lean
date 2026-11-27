import OuterScoreTransfer

open MeasureTheory Filter Set
open DRSelection.OuterWeak DRSelection.StochasticZ
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A small fitted score and a uniformly accurate Jacobian on the
segment from the truth to the fit suffice for the signed expansion.
The score law supplies the rate even if the statistic is nonmeasurable. -/
theorem root_representation (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → E) (S R : ℕ → Ω → F)
    (e : ℕ → Ω → ℝ) (J : E →L[ℝ] F) (K : F →L[ℝ] E) (left : Function.LeftInverse K J)
    (pos : ∀ n w, 0 ≤ e n w)
    (herr : Tendsto (fun p : ℕ × Ω => e p.1 p.2) (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0))
    (res : Tendsto (fun p : ℕ × Ω => ‖R p.1 p.2‖) (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0))
    (tight : OuterBounded atTop (fun _ => (P : Measure Ω).toOuterMeasure) (fun p => ‖S p.1 p.2‖))
    (inc : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure),
      ‖R p.1 p.2 - S p.1 p.2 - J (Z p.1 p.2)‖ ≤ e p.1 p.2 * ‖Z p.1 p.2‖) :
    OuterBounded atTop (fun _ => (P : Measure Ω).toOuterMeasure) (fun p => ‖Z p.1 p.2‖) ∧
    Tendsto (fun p : ℕ × Ω => Z p.1 p.2 + K (S p.1 p.2))
      (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0) := by
  let L := outerFilter atTop (fun _ : ℕ => (P : Measure Ω).toOuterMeasure)
  have remainder : ∀ᶠ p : ℕ × Ω in L,
      ‖Z p.1 p.2 + K (S p.1 p.2)‖ ≤ ‖K‖ * (‖R p.1 p.2‖ + e p.1 p.2 * ‖Z p.1 p.2‖) := by
    filter_upwards [inc] with p hp
    let z := Z p.1 p.2
    let r := R p.1 p.2
    let s := S p.1 p.2
    have eq : z + K s = K (r - (r - s - J z)) := by
      simp only [map_sub,left z]
      abel
    change ‖z + K s‖ ≤ ‖K‖*(‖r‖+e p.1 p.2*‖z‖)
    rw [eq]
    exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add_left hp ‖r‖)) (norm_nonneg _))
  have small : ∀ᶠ p : ℕ × Ω in L, ‖K‖ * e p.1 p.2 ≤ 1/2 := by
    have h : Tendsto (fun p : ℕ × Ω => ‖K‖ * e p.1 p.2) L (𝓝 0) := by simpa using herr.const_mul ‖K‖
    exact h.eventually_le_const (by norm_num)
  have rate : OuterBounded atTop (fun _ => (P : Measure Ω).toOuterMeasure) (fun p => ‖Z p.1 p.2‖) := by
    apply outerBounded_of_control (c := 2*‖K‖) (d := 1) _ _ (by positivity) zero_le_one _ tight
    filter_upwards [remainder,small,res.eventually_le_const zero_lt_one] with p hr he hR
    have h := norm_sub_le (Z p.1 p.2 + K (S p.1 p.2)) (K (S p.1 p.2))
    rw [add_sub_cancel_right] at h
    have h1 := K.le_opNorm (S p.1 p.2)
    have h2 := mul_le_mul_of_nonneg_right he (norm_nonneg (Z p.1 p.2))
    have h3 := mul_le_mul_of_nonneg_left hR (norm_nonneg K)
    nlinarith
  refine ⟨rate,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have prod := small_mul_outerBounded atTop (fun _ => (P : Measure Ω).toOuterMeasure)
    (fun p => e p.1 p.2) (fun p => ‖Z p.1 p.2‖) herr (fun p => pos _ _) (fun _ => norm_nonneg _) rate
  apply squeeze_zero' (Eventually.of_forall (fun p => norm_nonneg _)) remainder
  simpa using (res.add prod).const_mul ‖K‖

/-- The score derivative can be a different matrix at every point of the
segment. The convex mean-value inequality gives one uniform error bound. -/
theorem scaled_score_increment (f : E → F) (x y : E) (J : E →L[ℝ] F)
    (df : E → E →L[ℝ] F) (δ c : ℝ) (hc : 0 ≤ c)
    (der : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt f (df z) (segment ℝ x y) z)
    (err : ∀ z ∈ segment ℝ x y, ‖df z - J‖ ≤ δ) :
    ‖c • f y - c • f x - J (c • (y-x))‖ ≤ δ * ‖c • (y-x)‖ := by
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    der err (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [map_smul,← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg hc]
  calc _ ≤ c*(δ*‖y-x‖) := mul_le_mul_of_nonneg_left h hc
       _ = _ := by ring

end DRSelection.TwoStep
