import EmpiricalEntropy
import GaussianEdges
import Mathlib.Probability.Variance

/-! The paper centers the multiplier draws. Equivalently, center the
sampled score coefficients before projecting on the independent normals. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

noncomputable def sampleSq {N : ℕ} (f : Fin N → ℝ) : ℝ := (∑ i, f i^2)/N
noncomputable def sampleMean {N : ℕ} (f : Fin N → ℝ) : ℝ := (∑ i, f i)/N
noncomputable def loading {N : ℕ} (f : Fin N → ℝ) (i : Fin N) : ℝ := (f i-sampleMean f)/Real.sqrt N
noncomputable def projection {Ω : Type*} {N : ℕ} (f : Fin N → ℝ) (w : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, loading f i*w i ω

theorem projection_sub {Ω : Type*} {N : ℕ} (f g : Fin N → ℝ) (w : Fin N → Ω → ℝ) (ω : Ω) :
    projection (f-g) w ω = projection f w ω - projection g w ω := by
  unfold projection
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [loading,sampleMean,Pi.sub_apply,sum_sub_distrib]
  ring

theorem centered_energy {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    ∑ i, (loading f i)^2 ≤ sampleSq f := by
  let Q := indexLaw N
  letI := indexLaw_probability hN
  have mf : Measurable f := measurable_of_countable _
  have v := variance_le_expectation_sq (μ:=Q) mf.aestronglyMeasurable
  rw [variance_eq_integral mf.aemeasurable] at v
  simp only [Q,integral_indexLaw,Pi.pow_apply] at v
  simpa only [loading,sampleSq,sampleMean,div_pow, Real.sq_sqrt (Nat.cast_nonneg N),sum_div] using v

theorem sampleSq_triangle {N : ℕ} (f g h : Fin N → ℝ) :
    sampleSq (f-h) ≤ 2*(sampleSq (f-g)+sampleSq (g-h)) := by
  have point (i) : (f i-h i)^2 ≤ 2*((f i-g i)^2+(g i-h i)^2) := by
    nlinarith only [sq_nonneg (f i-2*g i+h i)]
  have sums := sum_le_sum (s := univ) fun i _ => point i
  simp only [←mul_sum,sum_add_distrib] at sums
  have q := div_le_div_of_nonneg_right sums (Nat.cast_nonneg (α:=ℝ) N)
  simp only [sampleSq,Pi.sub_apply]
  calc
    _ ≤ _ := q
    _ = _ := by ring

theorem sampleSq_symm {N : ℕ} (f g : Fin N → ℝ) : sampleSq (f-g) = sampleSq (g-f) := by
  unfold sampleSq
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem projection_abs_le {Ω : Type*} {N : ℕ} (hN : 0 < N)
    (f : Fin N → ℝ) (w : Fin N → Ω → ℝ) (ω : Ω) {s : ℝ} (hs : 0 ≤ s) (energy : sampleSq f ≤ s^2) :
    |projection f w ω| ≤ Real.sqrt (∑ i, w i ω^2) * s := by
  have nn : 0 ≤ ∑ i, w i ω^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq univ (loading f) (fun i => w i ω)
  have mag := mul_le_mul_of_nonneg_right ((centered_energy hN f).trans energy) nn
  change projection f w ω ^ 2 ≤ _ at cs
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hs)).1
  rw [sq_abs,mul_pow,Real.sq_sqrt nn,mul_comm]
  exact cs.trans mag

end DRSelection.FCLT.Chaining
