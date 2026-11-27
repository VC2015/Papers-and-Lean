import InferenceAlgebra
import Mathlib.Probability.Integration
import Mathlib.Probability.IdentDistrib

/-! The nE[scaled score products] convention in (D.22) and empirical
centering in Algorithm 3.2. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace DRSelection.Inference

/-- Let Wᵢ be independent observations, each with the same distribution
as reference observation X. For two measurable score coordinates g and h,
the same-observation product may have nonzero mean. Centering of g makes
all off-diagonal terms vanish, yielding the n factor in (D.22). -/
theorem iid_sample_score_moment {Ω T A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) (W : Fin n → Ω → A) (X : T → A)
    (indep : iIndepFun W μ) (same : ∀ i, IdentDistrib (W i) X μ ν)
    (g h : A → ℝ) (hg : Measurable g) (hh : Measurable h)
    (hgInt : Integrable (g ∘ X) ν) (hhInt : Integrable (h ∘ X) ν)
    (hghInt : Integrable (fun t => g (X t) * h (X t)) ν)
    (center : ∫ t, g (X t) ∂ν = 0) :
    (n : ℝ) * (∫ x, ((n : ℝ)⁻¹ * ∑ i, g (W i x)) *
                      ((n : ℝ)⁻¹ * ∑ j, h (W j x)) ∂μ)
      = ∫ t, g (X t) * h (X t) ∂ν := by
  have hgI i := ((same i).comp hg).integrable_iff.mpr hgInt
  have hhI i := ((same i).comp hh).integrable_iff.mpr hhInt
  have hOff i j (hne : i ≠ j) := (indep.indepFun hne).comp hg hh
  have hInt (i j : Fin n) : Integrable (fun x => g (W i x) * h (W j x)) μ := by
    by_cases heq : i = j
    · subst j
      exact ((same i).comp (hg.mul hh)).integrable_iff.mpr hghInt
    · exact (hOff i j heq).integrable_mul (hgI i) (hhI j)
  have hMoment (i j : Fin n) :
      (∫ x, g (W i x) * h (W j x) ∂μ)
        = if i = j then ∫ t, g (X t) * h (X t) ∂ν else 0 := by
    split_ifs with heq
    · subst j
      exact ((same i).comp (hg.mul hh)).integral_eq
    · have hz : (∫ x, (g ∘ W i) x ∂μ) = 0 := ((same i).comp hg).integral_eq.trans center
      exact ((hOff i j heq).integral_mul_of_integrable (hgI i) (hhI j)).trans
        (by rw [hz, zero_mul])
  have hexpand x : ((n : ℝ)⁻¹ * ∑ i, g (W i x)) * ((n : ℝ)⁻¹ * ∑ j, h (W j x)) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, g (W i x) * h (W j x) := by
    rw [mul_mul_mul_comm, ← pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finset_sum Finset.univ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
  simp_rw [integral_finset_sum Finset.univ (fun j _ => hInt _ j), hMoment]
  simp [Finset.sum_ite_eq, hn', pow_two]
  field_simp
  ring

/-- Centering either side gives the same finite-sample update, including
when a numerical or constrained fit leaves a nonzero mean influence value. -/
theorem center_either_factor {n : ℕ} (w a : Fin n → ℝ) :
    increment (fun i => w i - (n : ℝ)⁻¹ * ∑ j, w j) a =
      increment w (fun i => a i - (n : ℝ)⁻¹ * ∑ j, a j) := by
  simp only [increment, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Conditional on the fitted coefficients, the covariance of the centered-weight
one-step updates is the centered empirical cross product divided by n². -/
theorem centered_multiplier_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (w : Fin n → Ω → ℝ) (a b : Fin n → ℝ)
    (hInt : ∀ i, Integrable (w i) μ) (hMean : ∀ i, ∫ x, w i x ∂μ = 0)
    (hInt₂ : ∀ i j, Integrable (fun x => w i x * w j x) μ)
    (hMom : ∀ i j, ∫ x, w i x * w j x ∂μ = if i = j then 1 else 0) :
    let centered := fun x i => w i x - (n : ℝ)⁻¹ * ∑ j, w j x
    let A := fun x => increment (centered x) a
    let B := fun x => increment (centered x) b
    (∫ x, (A x - ∫ t, A t ∂μ) * (B x - ∫ t, B t ∂μ) ∂μ) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i, (a i - (n : ℝ)⁻¹ * ∑ j, a j) *
                             (b i - (n : ℝ)⁻¹ * ∑ j, b j) := by
  dsimp only
  simp_rw [center_either_factor]
  exact increment_covariance μ w _ _ hInt hMean hInt₂ hMom

end DRSelection.Inference
