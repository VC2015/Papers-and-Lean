import GenericML.SplitQuantiles
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Ring

/-! Mean pooling over a finite, nonempty collection of splits. The comparisons
hold for each realized collection, even when the split estimates depend on the
same observations and the targets vary from split to split. -/
open Finset MeasureTheory
namespace GenericML.MeanPooling
open FiniteSplits
noncomputable section
variable {k : ℕ}

/-- The endpoint difference of an interval obtained by averaging its endpoints
is exactly the average of the split-specific endpoint differences. -/
theorem averagedWidth (l u : Fin k → ℝ) :
    average u - average l = average (fun i => u i-l i) := by
  simp [average,Finset.sum_sub_distrib,sub_div]

private theorem average_const (hk : 0<k) (c : ℝ) : average (fun _ : Fin k => c) = c := by
  have hz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [average,hz]

/-- Jensen's inequality conditional on all observed split values. -/
theorem convexLoss (hk : 0<k) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (v : Fin k → ℝ) :
    g (average v) ≤ average (fun i => g (v i)) := by
  have hz : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have weights : ∑ _ : Fin k, (k:ℝ)⁻¹ = 1 := by simp [hz]
  have h := hg.map_sum_le (t:=Finset.univ) (w:=fun _ : Fin k => (k:ℝ)⁻¹)
    (p:=v) (fun i _ => by positivity) weights (fun i _ => Set.mem_univ _)
  simpa only [smul_eq_mul, ← Finset.mul_sum, average, div_eq_inv_mul] using h

/-- For split-specific targets, the loss at the two pooled means is bounded
by the mean of the paired losses. -/
theorem pooledErrorConvex (hk : 0<k) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (x θ : Fin k → ℝ) :
    g (average x-average θ) ≤ average (fun i => g (x i-θ i)) := by
  rw [averagedWidth θ x]
  exact convexLoss hk hg _

/-- For a common target, a convex loss of the estimation error can be
evaluated after pooling without increasing the average loss. -/
theorem fixedTargetConvexLoss (hk : 0<k) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (x : Fin k → ℝ) (t : ℝ) :
    g (average x-t) ≤ average (fun i => g (x i-t)) := by
  simpa only [average_const hk t] using pooledErrorConvex hk hg x (fun _ => t)

/-- Absolute error contracts with constant one, allowing a different target
for each split. -/
theorem pooledAbsoluteError (x θ : Fin k → ℝ) :
    |average x-average θ| ≤ average (fun i => |x i-θ i|) := by
  rw [averagedWidth θ x]
  simp only [average,abs_div,abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- This special case compares the mean estimator and each split estimator
at the same target. -/
theorem fixedTargetAbsoluteError (hk : 0<k) (x : Fin k → ℝ) (t : ℝ) :
    |average x-t| ≤ average (fun i => |x i-t|) := by
  simpa only [average_const hk t] using pooledAbsoluteError x (fun _ => t)

/-- The reduction in squared loss is the split variance, with divisor k. -/
theorem squaredLossDecomposition (hk : 0<k) (x : Fin k → ℝ) (t : ℝ) :
    average (fun i => (x i-t)^2) =
      (average x-t)^2 + average (fun i => (x i-average x)^2) := by
  let m := average x
  have hz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have ce : (∑ i,x i) = (k:ℝ)*m := by
    change _ = (k:ℝ)*((∑ i,x i)/(k:ℝ))
    field_simp
  change ((∑ i, (x i-t)^2)/(k:ℝ)) = (m-t)^2 + (∑ i,(x i-m)^2)/(k:ℝ)
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ce]
  field_simp
  ring

/-- The mean is the unique least-squares prediction of another split's
reported estimate for a uniformly sampled split. -/
theorem meanMinimizesSquaredLoss (hk : 0<k) (x : Fin k → ℝ) (t : ℝ) :
    average (fun i => (x i-average x)^2) ≤ average (fun i => (x i-t)^2) ∧
    (average (fun i => (x i-average x)^2) = average (fun i => (x i-t)^2) ↔ t=average x) := by
  rw [squaredLossDecomposition hk x t]
  constructor
  · linarith [sq_nonneg (average x-t)]
  · constructor
    · intro h
      nlinarith [sq_eq_zero_iff.mp (show (average x-t)^2=0 by linarith)]
    · rintro rfl
      simp

/-- When each split has its own target, the improvement equals the variance
of the paired errors, which can differ from the variance of the estimates. -/
theorem pairedSquaredLoss (hk : 0<k) (x θ : Fin k → ℝ) :
    average (fun i => (x i-θ i)^2) = (average x-average θ)^2 +
      average (fun i => ((x i-θ i)-(average x-average θ))^2) := by
  rw [averagedWidth θ x]
  simpa only [sub_zero] using squaredLossDecomposition hk (fun i => x i-θ i) 0

/-- Ordered endpoints give the same identity when widths are defined as
absolute lengths. -/
theorem averagedIntervalLength (l u : Fin k → ℝ) (ordered : ∀ i, l i ≤ u i) :
    |average u-average l| = average (fun i => |u i-l i|) := by
  have h : 0 ≤ average u-average l := by
    rw [averagedWidth]
    exact div_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (ordered i)) (Nat.cast_nonneg _)
  rw [abs_of_nonneg h,averagedWidth]
  simp only [abs_of_nonneg (sub_nonneg.mpr (ordered _))]

private def exampleLower (bad i : Fin 10) : ℝ := if i=bad then 20 else -1
private def exampleUpper (bad i : Fin 10) : ℝ := if i=bad then 21 else 1

/-- Each column covers zero on nine of ten equally likely realizations, yet
averaging the ten interval endpoints excludes zero for every realization. -/
theorem tenSplitCoverageCounterexample :
    ∃ L U : Fin 10 → Fin 10 → ℝ,
      (∀ bad i, (L bad i,U bad i) = if i=bad then (20,21) else (-1,1)) ∧
      (∀ i, (univ.filter (fun bad => L bad i ≤ 0 ∧ 0 ≤ U bad i)).card=9) ∧
      (∀ bad, average (L bad)=11/10 ∧ 0 ∉ Set.Icc (average (L bad)) (average (U bad))) := by
  classical
  refine ⟨exampleLower,exampleUpper,?_,?_,?_⟩
  · intro bad i
    by_cases h : i=bad <;> simp [exampleLower,exampleUpper,h]
  · intro i
    have h : univ.filter (fun bad => exampleLower bad i ≤ 0 ∧ 0 ≤ exampleUpper bad i) =
        univ.erase i := by
      ext bad
      by_cases e : i=bad <;> simp [exampleLower,exampleUpper,e,ne_comm]
    rw [h]
    simp
  · intro bad
    have val (i : Fin 10) : exampleLower bad i = (if i=bad then 21 else 0)-1 := by
      by_cases e : i=bad <;> norm_num [exampleLower,e]
    have low : average (exampleLower bad)=11/10 := by
      simp only [average,val,Finset.sum_sub_distrib]
      norm_num
    exact ⟨low,fun h => by linarith [h.1]⟩

/-- The pointwise convex comparison can be integrated over the common data.
No independence among split estimates is required. -/
theorem expectedConvexLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hk : 0<k) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (x θ : Ω → Fin k → ℝ)
    (pooled : Integrable (fun w => g (average (x w)-average (θ w))) μ)
    (split : Integrable (fun w => average (fun i => g (x w i-θ w i))) μ) :
    (∫ w,g (average (x w)-average (θ w)) ∂μ) ≤
      ∫ w,average (fun i => g (x w i-θ w i)) ∂μ :=
  integral_mono pooled split (fun w => pooledErrorConvex hk hg (x w) (θ w))

/-- Averaging over the data preserves the exact decomposition. The second
term on the right measures the split-to-split variation around the pooled
estimate within each data set. -/
theorem expectedSquaredLoss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hk : 0<k) (x : Ω → Fin k → ℝ) (t : ℝ)
    (pooled : Integrable (fun w => (average (x w)-t)^2) μ)
    (spread : Integrable (fun w => average (fun i => (x w i-average (x w))^2)) μ) :
    (∫ w,average (fun i => (x w i-t)^2) ∂μ) =
      (∫ w,(average (x w)-t)^2 ∂μ) +
      ∫ w,average (fun i => (x w i-average (x w))^2) ∂μ := by
  simp_rw [squaredLossDecomposition hk (x _) t]
  exact integral_add pooled spread

end
end GenericML.MeanPooling
