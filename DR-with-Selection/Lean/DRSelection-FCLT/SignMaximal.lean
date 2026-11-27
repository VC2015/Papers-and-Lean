import SymmetricCrossing
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Prefix maximal inequality for independent fair signs, allowing arbitrary loadings. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace DRSelection.Inference
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem sign_subgaussian (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Ω → ℝ) (hw : Measurable w) (hS : Q.map w = signLaw) (b : ℝ) :
    HasSubgaussianMGF (fun ω => b*w ω) ⟨b^2,sq_nonneg _⟩ Q := by
  have mg (t : ℝ) : mgf (fun ω => b*w ω) Q t = Real.cosh (t*b) := by
    change (∫ ω, Real.exp (t*(b*w ω)) ∂Q) = _
    rw [← integral_map (f := fun x : ℝ => Real.exp (t*(b*x))) hw.aemeasurable
      ((show Continuous (fun x : ℝ => Real.exp (t*(b*x))) by fun_prop).aestronglyMeasurable), hS, signLaw,
      integral_smul_measure, integral_add_measure integrable_dirac integrable_dirac]
    simp [Real.cosh_eq, smul_eq_mul]
    ring
  constructor
  · intro t
    exact Integrable.of_integral_ne_zero ((mg t).trans_ne (Real.cosh_pos _).ne')
  · intro t
    rw [mg]
    convert Real.cosh_le_exp_half_sq (t*b) using 2
    change b^2*t^2/2 = (t*b)^2/2
    ring

/-- Chernoff's bound for a sum of independent signs implies a quartic
bound with the squared sum of the squared loadings. -/
theorem sign_terminal_tail (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hS : ∀ i, Q.map (w i) = signLaw) (b : Fin n → ℝ) {u : ℝ} (hu : 0<u) :
    Q.real {ω | u ≤ ∑ i, b i*w i ω} ≤ 8*(∑ i, b i^2)^2/u^4 := by
  let v := ∑ i, b i^2
  have hv : 0 ≤ v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hv0 : v = 0
  · have hz (i : Fin n) : b i = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hv0 i (Finset.mem_univ i)
      simpa using hz
    simp [hz, not_le.mpr hu]
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have hI := hi.comp (fun i x => b i*x) (fun i => measurable_const.mul measurable_id)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) hI
    (fun i _ => sign_subgaussian Q (w i) (hw i) (hS i) (b i)) hu.le
  let a := u^2/(2*v)
  have ha : 0 < a := div_pos (sq_pos_of_pos hu) (by positivity)
  have htail' : Q.real {ω | u ≤ ∑ i, b i*w i ω} ≤ Real.exp (-a) := by
    convert htail using 2
    simp [a,v, neg_div]
  rw [Real.exp_neg] at htail'
  have hpow := Real.pow_div_factorial_le_exp a ha.le 2
  norm_num at hpow
  calc
    _ ≤ (Real.exp a)⁻¹ := htail'
    _ ≤ (a^2/2)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = 8 * v^2/u^4 := by dsimp [a]; field_simp; ring

/-- The maximal absolute fluctuation over every partial sum of independent
Rademacher signs has a bound uniform in the number of summands. -/
theorem rademacher_prefix_maximal (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hS : ∀ i, Q.map (w i) = signLaw) (b : Fin n → ℝ) {u : ℝ} (hu : 0<u) :
    Q.real {ω | ∃ j ≤ n, u ≤ |weightedPrefix b w j ω|} ≤
      32*(∑ i, b i^2)^2/u^4 := by
  let Hit := fun c : Fin n → ℝ => {ω | ∃ j ≤ n, u ≤ weightedPrefix c w j ω}
  have hup (c : Fin n → ℝ) : Q.real (Hit c) ≤ 16*(∑ i, c i^2)^2/u^4 := by
    have htail := sign_terminal_tail Q w hw hi hS c hu
    have hmax := symmetric_prefix_one_sided Q w hw hi c u
      (fun j => symmetric_sign_remainder_half Q w hw hi hS c j)
    apply (hmax.trans (mul_le_mul_of_nonneg_left htail (by norm_num))).trans
    apply le_of_eq
    ring
  have hsub : {ω | ∃ j ≤ n, u ≤ |weightedPrefix b w j ω|} ⊆ Hit b ∪ Hit (-b) := by
    rintro ω ⟨j,hj,h⟩
    rcases (le_abs.mp h) with p|q
    · exact Or.inl ⟨j,hj,p⟩
    · refine Or.inr ⟨j,hj,?_⟩
      have hn : weightedPrefix (-b) w j ω = -weightedPrefix b w j ω := by
        rw [weightedPrefix,weightedPrefix, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val<j <;> simp [hi]
      rw [hn]; linarith
  have hb := (measureReal_mono (μ := Q) hsub).trans (measureReal_union_le _ _)
  have hneg := hup (-b)
  simp only [Pi.neg_apply,neg_sq] at hneg
  exact (hb.trans (add_le_add (hup b) hneg)).trans (le_of_eq (by ring))

end DRSelection.Inference
