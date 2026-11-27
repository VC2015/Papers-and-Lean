import GaussianMultiplier
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace DRSelection.Inference

/-- A simultaneous edge bound may use any strictly positive upper bound σ on
the edge standard deviation, including when the edge itself is deterministic. -/
theorem gaussian_edge_tail {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {n : ℕ} (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hN : ∀ i, Q.map (w i) = gaussianReal 0 1) (b : Fin n → ℝ) (σ u : ℝ) (hσ : 0 < σ)
    (hv : (∑ i, b i^2) ≤ σ^2) :
    Q.real {ω | σ*u < |∑ i, b i * w i ω|} ≤ 2 * Real.exp (1/2-u) := by
  let H := fun c : Fin n → ℝ => {ω | σ*u ≤ ∑ i, c i * w i ω}
  have hup (c : Fin n → ℝ) (hc : (∑ i, c i^2) ≤ σ^2) : Q.real (H c) ≤ Real.exp (1/2-u) := by
    let Y := fun ω => ∑ i, c i * w i ω
    have hL := gaussian_projection Q w hw hi hN c
    have mg := mgf_gaussianReal hL σ⁻¹
    have hI : Integrable (fun ω => Real.exp (σ⁻¹ * Y ω)) Q :=
      Integrable.of_integral_ne_zero (mg.trans_ne (Real.exp_pos _).ne')
    have h := measure_ge_le_exp_mul_mgf (X := Y) (σ*u) (inv_nonneg.mpr hσ.le) hI
    change mgf Y Q σ⁻¹ = _ at mg
    rw [mg,zero_mul,zero_add,← Real.exp_add] at h
    apply h.trans (Real.exp_le_exp.mpr _)
    change -(σ⁻¹)*(σ*u) + (∑ i, c i^2)*σ⁻¹^2/2 ≤ _
    have h1 : σ⁻¹*σ = 1 := inv_mul_cancel₀ hσ.ne'
    have h2 : σ^2 * σ⁻¹^2 = 1 := by rw [←mul_pow,mul_comm σ, h1,one_pow]
    have hp := mul_le_mul_of_nonneg_right hc (sq_nonneg σ⁻¹)
    rw [h2] at hp
    rw [neg_mul, ← mul_assoc, h1, one_mul]
    linarith
  have hn := hup (-b) (by simpa only [Pi.neg_apply,neg_sq] using hv)
  have hs : {ω | σ*u < |∑ i, b i * w i ω|} ⊆ H b ∪ H (-b) := by
    intro ω h
    change σ*u < |∑ i, b i * w i ω| at h
    rcases lt_abs.mp h with h|h
    · exact Or.inl h.le
    · right
      change σ*u ≤ ∑ i, (-b) i * w i ω
      simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
      linarith
  exact ((measureReal_mono (μ := Q) hs).trans (measureReal_union_le _ _)).trans
    ((add_le_add (hup b hv) hn).trans (le_of_eq (by ring)))

end DRSelection.Inference
