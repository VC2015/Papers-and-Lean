import GenericML.MedianStability
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-! Prediction of a new uniform split after conditioning on the data.
The two coordinates of the product measure are drawn with replacement.
This permits the new split to coincide with the predictor split. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace GenericML.FiniteSplits
noncomputable section

def uniformSplit (k : ℕ) : Measure (Fin k) := (k : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformSplitProbability {k : ℕ} (hk : 0<k) : IsProbabilityMeasure (uniformSplit k) := by
  constructor
  have h : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  simp [uniformSplit,Measure.count_univ,ENat.card_eq_coe_fintype_card,h,ENNReal.inv_mul_cancel]

theorem uniformSplitIntegral {k : ℕ} (f : Fin k → ℝ) :
    (∫ i, f i ∂uniformSplit k) = average f := by
  simp [uniformSplit, average, integral_smul_measure, integral_count, div_eq_inv_mul]

/-- The target split is independent of the predictor split. In fact the
median competes with every prediction computed from the independent split.
Taking h=x gives precisely the comparison with another split estimate. -/
theorem medianSplitAbsoluteLoss {k l : ℕ} (hk : 0<k) (hl : 0<l)
    (x : Fin k → ℝ) (h : Fin l → ℝ) :
    (∫ i, |x i-quantile hk x (1/2) (by norm_num) (by norm_num)| ∂uniformSplit k) ≤
    ∫ w, |x w.2-h w.1| ∂(uniformSplit l).prod (uniformSplit k) := by
  letI := uniformSplitProbability hk
  letI := uniformSplitProbability hl
  rw [integral_prod _ Integrable.of_finite, uniformSplitIntegral,uniformSplitIntegral]
  apply average_const_le hl
  intro j
  rw [uniformSplitIntegral]
  exact medianMinimizesDeviation hk x (h j)

private theorem finiteL2 {k : ℕ} (hk : 0<k) (f : Fin k → ℝ) : MemLp f 2 (uniformSplit k) := by
  letI := uniformSplitProbability hk
  exact (memLp_two_iff_integrable_sq (AEStronglyMeasurable.of_discrete)).2 Integrable.of_finite

private theorem squaredPrediction {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (t : ℝ) :
    (∫ i,(x i-t)^2 ∂uniformSplit k) = variance x (uniformSplit k)+
        ((∫ i,x i ∂uniformSplit k)-t)^2 := by
  letI := uniformSplitProbability hk
  have ix : Integrable x (uniformSplit k) := Integrable.of_finite
  have is : Integrable (fun i => x i^2) (uniformSplit k) := Integrable.of_finite
  have mul : Integrable (fun i => (-2*t)*x i) (uniformSplit k) := ix.const_mul _
  have add : Integrable (fun i => x i^2+(-2*t)*x i) (uniformSplit k) := is.add mul
  have poly (i : Fin k) : (x i-t)^2 = x i^2 +(-2*t)*x i+t^2 := by ring
  simp_rw [poly]
  rw [integral_add add (integrable_const (t^2)),integral_add is mul,integral_const_mul]
  simp only [integral_const,measureReal_univ_eq_one,
    one_smul,variance_def' (finiteL2 hk x), Pi.pow_apply]
  ring

/-- Two independent copies have squared prediction loss precisely twice the
variance under the uniform split law. -/
theorem independentSplitSquaredLoss {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) :
    (∫ w,(x w.2-x w.1)^2 ∂(uniformSplit k).prod (uniformSplit k)) =
    2*variance x (uniformSplit k) := by
  letI := uniformSplitProbability hk
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [squaredPrediction hk x]
  rw [integral_add (integrable_const _) Integrable.of_finite]
  have shift (i) : ((∫ j,x j ∂uniformSplit k)-x i)^2 = (x i-(∫ j,x j ∂uniformSplit k))^2 := by ring
  simp only [shift,integral_const,measureReal_univ_eq_one,one_smul]
  rw [← variance_eq_integral (finiteL2 hk x).aestronglyMeasurable.aemeasurable]
  ring

/-- The mean–median distance is at most one standard deviation. First compare
absolute loss at the median and the mean. Then bound the mean absolute
deviation around the mean by the square root of its second moment. -/
theorem medianBiasSquared {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) :
    ((∫ i,x i ∂uniformSplit k)-central hk x)^2 ≤ variance x (uniformSplit k) := by
  letI := uniformSplitProbability hk
  let ν := uniformSplit k
  let a := ∫ i,x i ∂ν
  let m := central hk x
  have line : (∫ i,x i-m ∂ν)=a-m := by
    rw [integral_sub Integrable.of_finite (integrable_const m)]; simp [a]
  have bias : |a-m| ≤ ∫ i, |x i-m| ∂ν := by
    have h := norm_integral_le_integral_norm (μ:=ν) (fun i => x i-m)
    simpa only [line,Real.norm_eq_abs] using h
  have min : (∫ i,|x i-m| ∂ν) ≤ ∫ i,|x i-a| ∂ν := by
    change (∫ i,|x i-m| ∂uniformSplit k) ≤ ∫ i,|x i-a| ∂uniformSplit k
    rw [uniformSplitIntegral,uniformSplitIntegral]
    exact medianMinimizesDeviation hk x a
  have jensen := variance_nonneg (fun i => |x i-a|) ν
  rw [variance_def' (finiteL2 hk _)] at jensen
  simp only [Pi.pow_apply,sq_abs] at jensen
  have v : variance x ν = ∫ i,(x i-a)^2 ∂ν :=
    variance_eq_integral (finiteL2 hk x).aestronglyMeasurable.aemeasurable
  change (a-m)^2 ≤ variance x ν
  rw [v]
  have hsq := (sq_le_sq₀ (abs_nonneg (a-m)) ((abs_nonneg (a-m)).trans (bias.trans min))).2 (bias.trans min)
  rw [sq_abs] at hsq
  linarith

/-- The median's squared error for an independent target split is at most the
squared prediction error of an independently drawn split estimate. -/
theorem medianSplitSquaredLoss {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) :
    (∫ i,(x i-quantile hk x (1/2) (by norm_num) (by norm_num))^2 ∂uniformSplit k) ≤
      ∫ w,(x w.2-x w.1)^2 ∂(uniformSplit k).prod (uniformSplit k) := by
  rw [squaredPrediction hk x, independentSplitSquaredLoss hk x]
  change _ + (_-central hk x)^2 ≤ _
  linarith [medianBiasSquared hk x]

end
end GenericML.FiniteSplits
