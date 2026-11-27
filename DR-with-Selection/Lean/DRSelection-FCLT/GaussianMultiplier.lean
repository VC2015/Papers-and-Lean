import SampleScoreMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian

/-! Conditional on the observed sample, the estimated influence values are fixed.
A projection of the centered multiplier update therefore has a finite-sample
normal law, including when its variance vanishes. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators Topology
noncomputable section
namespace DRSelection.Inference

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

theorem gaussian_projection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (w : Fin n → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w P)
    (hN : ∀ i, P.map (w i) = standardNormal) (b : Fin n → ℝ) :
    P.map (fun ω => ∑ i, b i * w i ω) = gaussianReal 0 (projectionVariance b) := by
  have prodlaw := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hw i).aemeasurable).1 hi
  simp_rw [hN] at prodlaw
  have hm : Measurable (fun x : Fin n → ℝ => ∑ i, b i * x i) := by fun_prop
  change P.map ((fun x : Fin n → ℝ => ∑ i, b i * x i) ∘ fun ω i => w i ω) = _
  rw [← Measure.map_map hm (measurable_pi_lambda _ hw),prodlaw,gaussian_projection_product]

/-- Coefficient on observation i when projecting the vector of centered updates. -/
noncomputable def projectedLoading {n k : ℕ} (a : Fin k → Fin n → ℝ) (t : Fin k → ℝ) (i : Fin n) : ℝ :=
  (n:ℝ)⁻¹ * ∑ j, t j * (a j i - (n:ℝ)⁻¹ * ∑ l, a j l)

/-- Every finite family of thresholds, parameters and empirical-law evaluations may
use the same multiplier vector. Its projection along any t has the Gaussian law
with variance given by the centered empirical quadratic form. -/
theorem centered_projection_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n k : ℕ} (w : Fin n → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w P)
    (hN : ∀ i, P.map (w i) = standardNormal) (a : Fin k → Fin n → ℝ) (t : Fin k → ℝ) :
    P.map (fun ω => ∑ j, t j * increment
        (fun i => w i ω - (n:ℝ)⁻¹ * ∑ l, w l ω) (a j)) =
      gaussianReal 0 (projectionVariance (projectedLoading a t)) := by
  convert gaussian_projection P w hw hi hN (projectedLoading a t) using 2
  funext ω
  have center (j : Fin k) := center_either_factor (fun i => w i ω) (a j)
  simp only [center]
  simp only [increment,projectedLoading]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end DRSelection.Inference
