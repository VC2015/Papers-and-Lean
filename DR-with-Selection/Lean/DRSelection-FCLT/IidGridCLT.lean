import GridPopulation
import BoundedCharCLT
import IidGridTight
import FiniteLevy

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Inference
open scoped Topology NNReal
noncomputable section
namespace DRSelection.CLT

noncomputable def scaledGridLaw {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Fin k → ℝ)
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  ⟨P.map (scaledGridSum X n), isProbabilityMeasure_map (measurable_scaledGridSum X hX n).aemeasurable⟩

noncomputable def populationGaussian {k : ℕ} (μ : Measure (Fin k → ℝ))
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ) :
    ProbabilityMeasure (Fin k → ℝ) := ⟨gridGaussianLaw (gridMoment_psd μ hlp).sqrt, inferInstance⟩

theorem char_integral_grid {k : ℕ} (μ : Measure (Fin k → ℝ)) (t : Fin k → ℝ) :
    (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i * t i) : ℂ)*Complex.I) ∂μ) =
      charFun (μ.map (projection t)) 1 := by
  rw [charFun_apply_real,integral_map (continuous_projection t).measurable.aemeasurable]
  · simp only [Complex.ofReal_one,one_mul,projection,mul_comm (t _) (_ : ℝ)]
  · apply Continuous.aestronglyMeasurable
    fun_prop

theorem char_populationGaussian {k : ℕ} (μ : Measure (Fin k → ℝ)) (t : Fin k → ℝ)
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ) :
    charFun ((populationGaussian μ hlp : Measure _).map (projection t)) 1 =
      Complex.exp (-(↑(∫ x, (projection t x)^2 ∂μ) : ℂ)/2) := by
  change charFun ((gridGaussianLaw _).map (fun x => ∑ j, t j*x j)) 1 = _
  rw [gridGaussian_projection,charFun_gaussianReal]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero,zero_mul,zero_sub,one_pow,mul_one]
  rw [projected_variance_root μ t hlp]
  congr 1
  ring

theorem iid_grid_limit_of_cf {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin k → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ)
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ)
    (hzero : ∀ j, (∫ x, x j ∂μ) = 0)
    (hcf : ∀ t : Fin k → ℝ, Tendsto
      (fun n : ℕ => charFun (μ.map (projection t)) (Real.sqrt n)⁻¹ ^ n) atTop
      (𝓝 (Complex.exp (-(↑(∫ x, (projection t x)^2 ∂μ) : ℂ)/2)))) :
    Tendsto (scaledGridLaw P X hX) atTop (𝓝 (populationGaussian μ hlp)) := by
  apply DRSelection.FiniteLevy.weak_of_projected_characters (μ := scaledGridLaw P X hX) (ν := populationGaussian μ hlp)
    (isTightMeasureSet_scaledGridSum P μ X hX hi hlaw hlp hzero)
  intro t
  simp_rw [char_integral_grid]
  rw [char_populationGaussian]
  change Tendsto (fun n => charFun ((P.map (scaledGridSum X n)).map (projection t)) 1) _ _
  simp_rw [grid_projected_cf P μ X hX hi hlaw]
  exact hcf t

/-- Joint weak convergence of a finite vector of bounded centered iid marks,
including all cross-covariances and allowing a singular Gaussian limit. -/
theorem bounded_iid_grid_clt {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin k → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (B : Fin k → ℝ)
    (hb : ∀ j : Fin k, ∀ᵐ x ∂μ, |x j| ≤ B j)
    (hzero : ∀ j, (∫ x, x j ∂μ) = 0) :
    Tendsto (scaledGridLaw P X hX) atTop (𝓝 (populationGaussian μ
      (fun j => MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable (B j) (hb j)))) := by
  let hlp (j : Fin k) : MemLp (fun x : Fin k → ℝ => x j) 2 μ :=
    MemLp.of_bound (measurable_pi_apply j).aestronglyMeasurable (B j) (hb j)
  apply iid_grid_limit_of_cf P μ X hX hi hlaw hlp hzero
  intro t
  let ν := μ.map (projection t)
  have htm := (continuous_projection t).measurable
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map htm.aemeasurable
  have hB : ∀ᵐ z ∂ν, |z| ≤ ∑ j, |t j| * |B j| := by
    apply (ae_map_iff htm.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).2
    filter_upwards [ae_all_iff.mpr hb] with x hx
    change |∑ j, t j*x j| ≤ _
    apply (Finset.abs_sum_le_sum_abs (fun j => t j*x j) Finset.univ).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hx j).trans (le_abs_self _)) (abs_nonneg _)
  have hm : (∫ z, z ∂ν) = 0 := by
    change (∫ z, id z ∂μ.map (projection t)) = 0
    rw [integral_map htm.aemeasurable aestronglyMeasurable_id]
    exact projected_mean_zero μ t hlp hzero
  have hh := tendsto_charFun_pow ν _ (Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) hB hm
  rw [show (∫ z, z^2 ∂ν) = ∫ x, (projection t x)^2 ∂μ from
    integral_map htm.aemeasurable (by fun_prop)] at hh
  exact hh

end DRSelection.CLT
