import IidProjectionLaw
import FiniteGridGaussianLimit

open MeasureTheory ProbabilityTheory Matrix
open DRSelection.Inference
open scoped NNReal BigOperators ComplexOrder Topology
noncomputable section
namespace DRSelection.CLT

/-- The uncentered second-moment matrix is the covariance at a centered score. -/
noncomputable def gridMoment {k : ℕ} (μ : Measure (Fin k → ℝ)) : Matrix (Fin k) (Fin k) ℝ :=
  fun j l => ∫ x, x j * x l ∂μ

theorem projected_second_moment {k : ℕ} (μ : Measure (Fin k → ℝ)) (t : Fin k → ℝ)
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ) :
    (∫ x, (projection t x)^2 ∂μ) = ∑ j, ∑ l, (t j * t l) * gridMoment μ j l := by
  have expand (x : Fin k → ℝ) :
      (projection t x)^2 = ∑ j, ∑ l, (t j * t l) * (x j * x l) := by
    simp only [projection, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hi (j l : Fin k) : Integrable (fun x : Fin k → ℝ => (t j*t l)*(x j*x l)) μ :=
    ((hlp j).integrable_mul (hlp l)).const_mul _
  simp_rw [expand]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun l _ => hi j l))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun l _ => hi j l)]
  simp only [integral_const_mul,gridMoment]

theorem gridMoment_psd {k : ℕ} (μ : Measure (Fin k → ℝ))
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ) :
    (gridMoment μ).PosSemidef := by
  constructor
  · ext j l
    simp [Matrix.conjTranspose_apply,gridMoment,mul_comm]
  · intro t
    have h := integral_nonneg (μ := μ) (fun x : Fin k → ℝ => sq_nonneg (projection t x))
    rw [projected_second_moment μ t hlp] at h
    apply le_trans h
    apply le_of_eq
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- The canonical Gaussian law is defined even for a singular second-moment matrix. -/
theorem projected_variance_root {k : ℕ} (μ : Measure (Fin k → ℝ)) (t : Fin k → ℝ)
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ) :
    ((projectionVariance (fun i => ∑ j, t j * (gridMoment_psd μ hlp).sqrt j i) : ℝ≥0) : ℝ)
      = ∫ x, (projection t x)^2 ∂μ := by
  let S := (gridMoment_psd μ hlp).sqrt
  have hG : gridCov S = gridMoment μ := by
    have hh : gridCov S = S * Sᴴ := by
      ext j l
      simp [gridCov,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [hh,(gridMoment_psd μ hlp).posSemidef_sqrt.isHermitian,(gridMoment_psd μ hlp).sqrt_mul_self]
  change (∑ i, (∑ j, t j * S j i)^2) = _
  rw [projected_second_moment μ t hlp, ← hG]
  simp only [pow_two,gridCov,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem projected_mean_zero {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (t : Fin k → ℝ) (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ)
    (hzero : ∀ j, (∫ x, x j ∂μ) = 0) : (∫ x, projection t x ∂μ) = 0 := by
  unfold projection
  rw [integral_finset_sum _ (fun j _ => ((hlp j).integrable (by norm_num)).const_mul (t j))]
  simp [integral_const_mul,hzero]

end DRSelection.CLT
