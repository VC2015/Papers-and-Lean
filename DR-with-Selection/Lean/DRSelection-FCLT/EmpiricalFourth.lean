import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open ProbabilityTheory MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace DRSelection.Empirical
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Unnormalized empirical partialSum sum of n real observations. -/
noncomputable def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) := ∑ i ∈ Finset.range n, X i w

private theorem split {S X : Ω → ℝ} (hmS : Measurable S) (hmX : Measurable X)
    {a b : ℝ} (hS : ∀ w, |S w| ≤ a) (hX : ∀ w, |X w| ≤ b)
    (hi : IndepFun S X P) (hzeroS : ∫ w, S w ∂P = 0) (hzeroX : ∫ w, X w ∂P = 0) :
    (∫ w, (S w+X w)^2 ∂P) = (∫ w, S w^2 ∂P) + (∫ w, X w^2 ∂P) ∧
    (∫ w, (S w+X w)^4 ∂P) = (∫ w, S w^4 ∂P) + (∫ w, X w^4 ∂P) +
      6*(∫ w, S w^2 ∂P)*(∫ w, X w^2 ∂P) := by
  have ia (k l : ℕ) : Integrable (fun w => S w^k * X w^l) P := by
    apply (integrable_const (a^k*b^l)).mono'
      ((hmS.pow_const k).mul (hmX.pow_const l)).aestronglyMeasurable
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS w) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hX w) _)
      (pow_nonneg (abs_nonneg _) _) (pow_nonneg ((abs_nonneg _).trans (hS w)) _)
  have iS (k : ℕ) : Integrable (fun w => S w^k) P := by simpa using ia k 0
  have iX (l : ℕ) : Integrable (fun w => X w^l) P := by simpa using ia 0 l
  have prod (k l : ℕ) : (∫ w, S w^k * X w^l ∂P) =
      (∫ w, S w^k ∂P)*(∫ w, X w^l ∂P) :=
    (hi.comp (measurable_id.pow_const k) (measurable_id.pow_const l)).integral_mul_of_integrable
      (iS k) (iX l)
  constructor
  · have ex (w : Ω) : (S w+X w)^2 = S w^2 + X w^2 + 2*(S w^1*X w^1) := by ring
    simp_rw [ex]
    erw [integral_add ((iS 2).add (iX 2)) ((ia 1 1).const_mul 2),
      integral_add (iS 2) (iX 2), integral_const_mul, prod]
    simp [hzeroS,hzeroX]
  · have ex (w : Ω) : (S w+X w)^4 = (S w^4 + X w^4) +
        ((4*(S w^3*X w^1) + 6*(S w^2*X w^2)) + 4*(S w^1*X w^3)) := by ring
    simp_rw [ex]
    have i31 := (ia 3 1).const_mul 4
    have i22 := (ia 2 2).const_mul 6
    have i13 := (ia 1 3).const_mul 4
    erw [integral_add ((iS 4).add (iX 4)) ((i31.add i22).add i13),
      integral_add (iS 4) (iX 4), integral_add (i31.add i22) i13, integral_add i31 i22]
    have z31 : (∫ w, S w^3*X w ∂P) = 0 := by simpa [hzeroX] using prod 3 1
    have z13 : (∫ w, S w*X w^3 ∂P) = 0 := by simpa [hzeroS] using prod 1 3
    simp only [integral_const_mul,prod,pow_one,z31,z13,hzeroS,hzeroX,zero_mul,mul_zero,add_zero,zero_add]
    ring

/-- Exact second and fourth moments for a sum of independent centered
bounded observations with common second and fourth moments. -/
theorem sum_moments {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) {M v m : ℝ} (hM : ∀ i w, |X i w| ≤ M)
    (h₀ : ∀ i, ∫ w, X i w ∂P = 0)
    (h₂ : ∀ i, ∫ w, (X i w)^2 ∂P = v) (h₄ : ∀ i, ∫ w, (X i w)^4 ∂P = m) (n : ℕ) :
    (∫ w, (partialSum X n w)^2 ∂P) = n*v ∧
    (∫ w, (partialSum X n w)^4 ∂P) = n*m + 3*(n:ℝ)*(n-1)*v^2 := by
  have si (i : ℕ) : Integrable (X i) P :=
    (integrable_const M).mono' (hm i).aestronglyMeasurable (ae_of_all _ (hM i))
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have sm : Measurable (partialSum X n) := Finset.measurable_sum _ fun i _ => hm i
    have sb (w : Ω) : |partialSum X n w| ≤ (n:ℝ)*M := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => hM i w)).trans_eq (by simp))
    have sz : (∫ w, partialSum X n w ∂P) = 0 := by
      simp only [partialSum,integral_finset_sum _ (fun i _ => si i),h₀,Finset.sum_const_zero]
    have indep : IndepFun (partialSum X n) (X n) P := by
      rw [show partialSum X n = ∑ j ∈ Finset.range n, X j from by ext w; simp [partialSum]]
      exact hi.indepFun_sum_range_succ hm n
    have H := split sm (hm n) sb (hM n) indep sz (h₀ n)
    simp only [partialSum,Finset.sum_range_succ] at H ⊢
    unfold partialSum at ih
    rw [ih.1,ih.2,h₂ n,h₄ n] at H
    push_cast
    constructor
    · rw [H.1]; ring
    · rw [H.2]; ring

end DRSelection.Empirical
