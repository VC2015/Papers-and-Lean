import GenericML.Normal
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Variance
import Mathlib.Tactic.Ring

/-! Appendix J. Finite bounds for the conditional block calculations and the
transfer of the one-sided normal approximation to a comparison statistic. -/
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory Topology
namespace GenericML.BlockComparisons
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated expectation of nonnegative factors. Taking g and f to be the
cubed norms of the regressors and the residual establishes the moment bound
in revised D.1 directly, including integrability when the bounds are finite. -/
theorem conditionalScoreMoment {Z F : Type*} [MeasurableSpace Z] [MeasurableSpace F]
    (μ : Measure Z) [SFinite μ] (κ : Kernel Z F) [IsSFiniteKernel κ]
    (g : Z → ℝ≥0∞) (f : F → ℝ≥0∞) (mg : Measurable g) (mf : Measurable f)
    {B C : ℝ≥0∞} (regressor : (∫⁻ z, g z ∂μ) ≤ B)
    (residual : ∀ᵐ z ∂μ, (∫⁻ e, f e ∂κ z) ≤ C) :
    (∫⁻ p, g p.1 * f p.2 ∂(μ ⊗ₘ κ)) ≤ B*C := by
  have meas : Measurable (fun p : Z × F => g p.1 * f p.2) :=
    (mg.comp measurable_fst).mul (mf.comp measurable_snd)
  rw [Measure.lintegral_compProd (μ := μ) (κ := κ) meas]
  simp_rw [lintegral_const_mul _ mf]
  calc
    _ ≤ ∫⁻ z, g z*C ∂μ := lintegral_mono_ae (residual.mono fun z h => mul_le_mul_left' h _)
    _ = _ := lintegral_mul_const C mg
    _ ≤ _ := mul_le_mul_right' regressor C

/-- The raw meat in each contrast is its variance plus the squared score drift.
Averaging over blocks permits the individual drifts to be nonzero. -/
theorem blockMeatDecomposition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : ℕ} (u : Fin g → Ω → ℝ) (sq : ∀ i, MemLp (u i) 2 P) :
    (∑ i, ∫ ω, (u i ω)^2 ∂P) / (g:ℝ) =
      (∑ i, variance (u i) P)/(g:ℝ) + (∑ i, (∫ ω, u i ω ∂P)^2)/(g:ℝ) := by
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [variance_def' (sq i)]
  simp only [Pi.pow_apply, sub_add_cancel]

/-- The squared norms of the block score drifts at the projection coefficient.
Here δ is the change from the candidate to the projection coefficient. -/
theorem adjustedDrift {g : ℕ} (r : Fin g → E) (K : Fin g → E →L[ℝ] E)
    (δ : E) {M : ℝ} (uniform : ∀ i, ‖K i‖ ≤ M) :
    (∑ i, ‖r i - K i δ‖^2) ≤
      2 * (∑ i, ‖r i‖^2) + 2 * (g:ℝ) * (M * ‖δ‖)^2 := by
  have each (i : Fin g) : ‖r i - K i δ‖^2 ≤ 2*‖r i‖^2 + 2*(M*‖δ‖)^2 := by
    have hb := (K i).le_opNorm δ
    have hn := (norm_sub_le (r i) (K i δ)).trans
      (add_le_add_left (hb.trans (mul_le_mul_of_nonneg_right (uniform i) (norm_nonneg _))) _)
    nlinarith [sq_nonneg (‖r i‖-M*‖δ‖), mul_self_le_mul_self (norm_nonneg _) hn]
  have h := sum_le_sum (s := univ) fun i _ => each i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith only [h]

/-- This is the fitted-score replacement bound in J.1. The maximum Gram
norm is needed only once, the other factor is its sum over blocks. -/
theorem fittedScoreSquares {g : ℕ} (K : Fin g → E →L[ℝ] E) (δ : E)
    {M : ℝ} (bound : ∀ i, ‖K i‖ ≤ M) :
    (∑ i, ‖K i δ‖ ^ 2) ≤ ‖δ‖ ^ 2 * M * ∑ i, ‖K i‖ := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h1 := mul_self_le_mul_self (norm_nonneg _) ((K i).le_opNorm δ)
  have h2 := mul_le_mul_of_nonneg_left (bound i) (norm_nonneg (K i))
  calc
    ‖K i δ‖^2 ≤ ‖K i‖^2 * ‖δ‖^2 := by nlinarith only [h1]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖δ‖)]

/-- Change in the empirical meat along any contrast. Taking each coordinate
and each sum of two coordinates gives matrix entries by polarization. -/
theorem meatDifference {g : ℕ} (u d : Fin g → ℝ) :
    |(∑ i, (u i + d i)^2) - ∑ i, (u i)^2| ≤
      2 * Real.sqrt (∑ i, (u i)^2) * Real.sqrt (∑ i, (d i)^2) + ∑ i, (d i)^2 := by
  have eqn : (∑ i, (u i+d i)^2)-(∑ i, (u i)^2) = 2 * (∑ i, u i*d i) + ∑ i, (d i)^2 := by
    simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
    ring
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |u i|) (fun i => |d i|)
  simp only [sq_abs] at cs
  have ab := abs_sum_le_sum_abs (fun i => u i*d i) univ
  simp only [abs_mul] at ab
  have nn : 0 ≤ ∑ i, (d i)^2 := sum_nonneg fun i _ => sq_nonneg _
  rw [eqn]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg nn, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [ab.trans cs]

/-- Compare the two normalized least-squares errors by the resolvent
identity. G and H are the two invertible sample Gram operators. -/
theorem comparisonNormalEquations (G H : E ≃L[ℝ] E) (u v : E) :
    ‖G.symm u - H.symm v‖ ≤
      ‖(G.symm : E →L[ℝ] E)‖ * (‖u-v‖ +
        ‖(H : E →L[ℝ] E) - (G : E →L[ℝ] E)‖ * ‖(H.symm : E →L[ℝ] E)‖ * ‖v‖) := by
  have iden : G.symm u - H.symm v =
      G.symm ((u-v) + ((H : E →L[ℝ] E) - (G : E →L[ℝ] E)) (H.symm v)) := by simp
  rw [iden]
  apply ((G.symm : E →L[ℝ] E).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  exact (((H : E →L[ℝ] E) - (G : E →L[ℝ] E)).le_opNorm _).trans
    (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((H.symm : E →L[ℝ] E).le_opNorm v) (norm_nonneg _))

/-- Once two studentized statistics are close, R1 for the comparison statistic
transfers uniformly in the cutoff. Both random variables live on the same data. -/
theorem transferNormalCDF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) {η δ : ℝ} (hd : 0 ≤ δ)
    (refBound : ∀ z, |P.real {ω | Y ω < z} - Normal.cdf z| ≤ η) (z : ℝ) :
    |P.real {ω | X ω < z} - Normal.cdf z| ≤
      η + δ / Real.sqrt (2*Real.pi) + P.real {ω | δ < |X ω-Y ω|} := by
  let bad := {ω | δ < |X ω-Y ω|}
  have inclus (S T : Ω → ℝ) (c : ℝ) (sym : ∀ ω, |S ω-T ω| = |X ω-Y ω|) :
      {ω | S ω < c} ⊆ {ω | T ω < c+δ} ∪ bad := by
    intro ω h
    change S ω < c at h
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · left
      have hw : |X ω-Y ω| ≤ δ := le_of_not_gt hb
      rw [← sym ω] at hw
      change T ω < c + δ
      linarith [(abs_le.mp hw).1]
  have up := (measureReal_mono (μ := P) (inclus X Y z (fun _ => rfl))).trans (measureReal_union_le _ _)
  have dn := (measureReal_mono (μ := P) (inclus Y X (z-δ) (fun ω => abs_sub_comm _ _))).trans (measureReal_union_le _ _)
  rw [sub_add_cancel] at dn
  have cdown := Normal.cdf_add_le (z-δ) δ hd
  rw [sub_add_cancel] at cdown
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (refBound (z-δ))).1],
    by linarith [(abs_le.mp (refBound (z+δ))).2, Normal.cdf_add_le z δ hd]⟩

/-- Uniform R1 follows from R1 for the reference and convergence in probability
of the difference of the two studentized statistics, on varying sample spaces. -/
theorem transferR1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ∀ n, Ω n → ℝ)
    (reference : ∀ η > 0, ∀ᶠ n in atTop, ∀ z, |(P n).real {ω | Y n ω < z} - Normal.cdf z| ≤ η)
    (close : ∀ δ > 0, ∀ η > 0, ∀ᶠ n in atTop, (P n).real {ω | δ < |X n ω - Y n ω|} ≤ η) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, |(P n).real {ω | X n ω < z} - Normal.cdf z| ≤ ε := by
  intro ε he
  have q : 0 < ε/3 := by linarith
  let δ := ε/3 * Real.sqrt (2*Real.pi)
  have hd : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [reference (ε/3) q, close δ hd (ε/3) q] with n hr hc
  intro z
  have h := transferNormalCDF (P n) (X n) (Y n) hd.le hr z
  have de : δ / Real.sqrt (2*Real.pi) = ε/3 := by
    dsimp [δ]
    exact mul_div_cancel_right₀ _ (by positivity)
  linarith

end
end GenericML.BlockComparisons
