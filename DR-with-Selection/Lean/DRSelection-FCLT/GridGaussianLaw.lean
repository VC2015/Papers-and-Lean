import GaussianMultiplier
import Mathlib.Analysis.InnerProductSpace.PiL2
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace DRSelection.Inference

/-- On a finite grid, scalar projection laws determine the joint law. -/
theorem grid_measure_ext {k : ℕ} {P Q : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ t : Fin k → ℝ, P.map (fun x => ∑ j, t j * x j) = Q.map (fun x => ∑ j, t j * x j)) :
    P = Q := by
  let e := (EuclideanSpace.equiv (Fin k) ℝ).symm
  have hE : P.map e = Q.map e := by
    apply Measure.ext_of_charFun
    funext t
    let proj := fun x : Fin k → ℝ => ∑ j, t j * x j
    have hp : Measurable proj := by unfold proj; fun_prop
    have rep (L : Measure (Fin k → ℝ)) : charFun (L.map e) t = charFun (L.map proj) 1 := by
      rw [charFun_apply,charFun_apply_real,integral_map e.continuous.measurable.aemeasurable,
        integral_map hp.aemeasurable]
      · apply integral_congr_ae
        filter_upwards with x
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, proj, e]
      · apply Continuous.aestronglyMeasurable; fun_prop
      · apply Continuous.aestronglyMeasurable; fun_prop
    rw [rep P,rep Q,h (fun j => t j)]
  have eq := congrArg (Measure.map e.symm) hE
  simpa only [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    e.symm_comp_self, Measure.map_id] using eq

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

theorem gridGaussianLaw_eq_of_cov {k m n : ℕ} (A : Fin k → Fin m → ℝ) (B : Fin k → Fin n → ℝ)
    (h : gridCov A = gridCov B) : gridGaussianLaw A = gridGaussianLaw B := by
  apply grid_measure_ext
  intro t
  rw [gridGaussian_projection,gridGaussian_projection]
  congr 1
  apply Subtype.ext
  have expand {s : ℕ} (C : Fin k → Fin s → ℝ) :
      (∑ i, (∑ j, t j * C j i)^2) = ∑ j, ∑ l, t j * t l * gridCov C j l := by
    simp only [pow_two, gridCov,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact (expand A).trans ((congrArg (fun S : Fin k → Fin k → ℝ => ∑ j, ∑ l, t j*t l*S j l) h).trans (expand B).symm)

/-- Conditional law of the simultaneous centered multiplier updates on an arbitrary finite grid. -/
theorem centered_grid_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n k : ℕ} (w : Fin n → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w P)
    (hN : ∀ i, P.map (w i) = gaussianReal 0 1) (a : Fin k → Fin n → ℝ) :
    P.map (fun ω j => increment (fun i => w i ω - (n:ℝ)⁻¹ * ∑ l, w l ω) (a j)) =
      gridGaussianLaw (fun j i => (n:ℝ)⁻¹ * (a j i - (n:ℝ)⁻¹ * ∑ l, a j l)) := by
  let B := fun j i => (n:ℝ)⁻¹ * (a j i - (n:ℝ)⁻¹ * ∑ l, a j l)
  have prodlaw := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hw i).aemeasurable).1 hi
  simp_rw [hN] at prodlaw
  change _ = (Measure.pi _).map (gridTransform B)
  rw [← prodlaw,Measure.map_map (gridTransform_measurable B) (measurable_pi_lambda _ hw)]
  congr 1
  funext ω j
  have hc := center_either_factor (fun i => w i ω) (a j)
  rw [hc]
  simp only [increment,Function.comp_apply,gridTransform,B,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DRSelection.Inference
