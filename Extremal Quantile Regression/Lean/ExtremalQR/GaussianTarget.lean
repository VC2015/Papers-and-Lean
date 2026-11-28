import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Tactic

/-! # Gaussian limits on a finite set of coordinates

The construction uses the positive-semidefinite square root of the covariance and allows
singular Gaussian laws. The product Gaussian and its linear projection are adapted from
the DR-with-Selection certification.
-/
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology BigOperators ComplexOrder
noncomputable section
namespace ExtremalQR.GaussianTarget

private abbrev standardNormal := gaussianReal 0 1

/-- Variance of a standard Gaussian multiplier projection. -/
noncomputable def projectionVariance {n : ℕ} (b : Fin n → ℝ) : ℝ≥0 :=
  ⟨∑ i, (b i)^2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

theorem gaussian_projection_product {n : ℕ} (b : Fin n → ℝ) :
    (Measure.pi (fun _ : Fin n => standardNormal)).map (fun w => ∑ i, b i * w i) =
      gaussianReal 0 (projectionVariance b) := by
  let μ := Measure.pi (fun _ : Fin n => standardNormal)
  let X := fun w : Fin n → ℝ => ∑ i, b i * w i
  have mX : Measurable X := by unfold X; fun_prop
  apply Measure.ext_of_charFun
  funext t
  let f := fun i (w : ℝ) => Complex.exp (↑(t*b i) * (w:ℂ) * Complex.I)
  calc
    charFun (μ.map X) t = ∫ w, Complex.exp ((t:ℂ) * ↑(X w) * Complex.I) ∂μ := by
      rw [charFun_apply_real,integral_map mX.aemeasurable]
      exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    _ = ∫ w, ∏ i, f i (w i) ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      dsimp [X, f]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∏ i, ∫ w, f i w ∂standardNormal := by
      exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ) f
        (fun _ => MeasureSpace.mk standardNormal) (fun _ => (inferInstance : SigmaFinite standardNormal))
    _ = ∏ i, charFun standardNormal (t*b i) := by simp only [charFun_apply_real, f]
    _ = charFun (gaussianReal 0 (projectionVariance b)) t := by
      simp only [standardNormal,charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,
        NNReal.coe_one,Complex.ofReal_one,one_mul,zero_sub]
      rw [← Complex.exp_sum]
      congr 1
      change _ = -((↑(∑ i, (b i)^2):ℂ) * (t:ℂ)^2 / 2)
      push_cast
      rw [Finset.sum_mul,Finset.sum_div,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

noncomputable def gridTransform {k n : ℕ} (B : Fin k → Fin n → ℝ) (x : Fin n → ℝ) (j : Fin k) : ℝ :=
  ∑ i, B j i * x i

noncomputable def gridCov {k n : ℕ} (B : Fin k → Fin n → ℝ) (j l : Fin k) : ℝ :=
  ∑ i, B j i * B l i

noncomputable def gridGaussianLaw {k n : ℕ} (B : Fin k → Fin n → ℝ) : Measure (Fin k → ℝ) :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (gridTransform B)

theorem gridTransform_measurable {k n : ℕ} (B : Fin k → Fin n → ℝ) : Measurable (gridTransform B) := by
  unfold gridTransform
  fun_prop

instance gridGaussianLaw_probability {k n : ℕ} (B : Fin k → Fin n → ℝ) :
    IsProbabilityMeasure (gridGaussianLaw B) := isProbabilityMeasure_map (gridTransform_measurable B).aemeasurable

theorem gridGaussian_projection {k n : ℕ} (B : Fin k → Fin n → ℝ) (t : Fin k → ℝ) :
    (gridGaussianLaw B).map (fun x => ∑ j, t j * x j) =
      gaussianReal 0 (projectionVariance (fun i => ∑ j, t j * B j i)) := by
  rw [gridGaussianLaw,Measure.map_map (by fun_prop) (gridTransform_measurable B)]
  convert gaussian_projection_product (fun i => ∑ j, t j * B j i) using 2
  funext x
  simp only [Function.comp_apply,gridTransform,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- A symmetric real matrix is positive semidefinite whenever its quadratic form is
nonnegative in every direction. -/
theorem psd_of_quadratic {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    (hs : ∀ i j, D i j = D j i)
    (hq : ∀ t : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, (t i*t j)*D i j) : D.PosSemidef := by
  constructor
  · ext i j
    simpa [Matrix.conjTranspose_apply] using hs j i
  · intro t
    apply le_trans (hq t)
    apply le_of_eq
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem root_covariance {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    (hD : D.PosSemidef) (t : Fin k → ℝ) :
    ((projectionVariance (fun i => ∑ j, t j * hD.sqrt j i) : ℝ≥0) : ℝ) =
      ∑ i, ∑ j, (t i*t j)*D i j := by
  let S := hD.sqrt
  have hG : gridCov S = D := by
    have hh : gridCov S = S * Sᴴ := by
      ext j l
      simp [gridCov,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [hh,hD.posSemidef_sqrt.isHermitian,hD.sqrt_mul_self]
  change (∑ i, (∑ j, t j * S j i)^2) = _
  rw [← hG]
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

/-- Every real, symmetric positive-semidefinite covariance matrix defines a centered
Gaussian vector with the specified characteristic function. -/
theorem exists_gaussian_target {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) (hD : D.PosSemidef) :
    ∃ G : ProbabilityMeasure (Fin k → ℝ), ∀ t : Fin k → ℝ,
      (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i * t i) : ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2) := by
  refine ⟨⟨gridGaussianLaw hD.sqrt, inferInstance⟩, ?_⟩
  intro t
  let proj := fun x : Fin k → ℝ => ∑ i, t i*x i
  have hm : Measurable proj := by dsimp [proj]; fun_prop
  have rep : (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i * t i) : ℂ)*Complex.I)
      ∂(gridGaussianLaw hD.sqrt)) = charFun ((gridGaussianLaw hD.sqrt).map proj) 1 := by
    rw [charFun_apply_real, integral_map hm.aemeasurable]
    · simp [proj, mul_comm (t _) (_ : ℝ)]
    · apply Continuous.aestronglyMeasurable
      fun_prop
  change (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i * t i) : ℂ)*Complex.I) ∂(gridGaussianLaw hD.sqrt)) = _
  rw [rep, gridGaussian_projection, charFun_gaussianReal, root_covariance D hD t]
  simp
  ring_nf
end ExtremalQR.GaussianTarget
