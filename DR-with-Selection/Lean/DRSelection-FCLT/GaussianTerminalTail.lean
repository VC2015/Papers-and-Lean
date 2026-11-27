import GaussianPrefix
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace DRSelection.Inference

theorem centered_normal_nonnegative_half {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (Y : Ω → ℝ) (hY : Measurable Y)
    (v : ℝ≥0) (hN : Q.map Y = gaussianReal 0 v) : 1/2 ≤ Q.real {ω | 0 ≤ Y ω} := by
  let γ := gaussianReal 0 v
  have hsym : γ.map (fun x : ℝ => -x) = γ := by
    simpa [γ] using gaussianReal_map_const_mul (μ := 0) (v := v) (-1)
  have he : γ.real (Iic 0) = γ.real (Ici 0) := by
    conv_rhs => rw [← hsym]
    rw [map_measureReal_apply measurable_neg measurableSet_Ici]
    congr 1
    ext x
    change x ≤ 0 ↔ 0 ≤ -x
    simp
  have hu : Iic (0:ℝ) ∪ Ici 0 = univ := by ext x; simp [le_total x 0]
  have hb := measureReal_union_le (μ := γ) (Iic (0:ℝ)) (Ici 0)
  rw [hu,measureReal_univ_eq_one,he] at hb
  change 1/2 ≤ Q.real (Y ⁻¹' Ici 0)
  rw [← map_measureReal_apply hY measurableSet_Ici,hN]
  change 1/2 ≤ γ.real (Ici 0)
  linarith

theorem centered_normal_tail_quartic {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (Y : Ω → ℝ) (hY : Measurable Y)
    (v : ℝ≥0) (hN : Q.map Y = gaussianReal 0 v) {u : ℝ} (hu : 0 < u) :
    Q.real {ω | u ≤ Y ω} ≤ 8*(v:ℝ)^2/u^4 := by
  by_cases hv : v = 0
  · subst v
    change Q.real (Y ⁻¹' Ici u) ≤ _
    rw [← map_measureReal_apply hY measurableSet_Ici,hN,gaussianReal_zero_var]
    simp [measureReal_def,Set.indicator_of_not_mem (show (0:ℝ) ∉ Ici u from not_le.mpr hu)]
  have hv' : 0 < (v:ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_ne v.2 (Ne.symm hv))
  let t := u / (v:ℝ)
  have mg := mgf_gaussianReal hN t
  have hI : Integrable (fun ω => Real.exp (t * Y ω)) Q := Integrable.of_integral_ne_zero (mg.trans_ne (Real.exp_pos _).ne')
  have htail := measure_ge_le_exp_mul_mgf (X := Y) u (div_nonneg hu.le hv'.le) hI
  rw [mg,zero_mul,zero_add,← Real.exp_add] at htail
  let a := u^2/(2*(v:ℝ))
  have ha : 0 < a := div_pos (sq_pos_of_pos hu) (by positivity)
  have hex : -t*u + (v:ℝ)*t^2/2 = -a := by unfold t a; field_simp; ring
  rw [hex,Real.exp_neg] at htail
  have hpow := Real.pow_div_factorial_le_exp a ha.le 2
  norm_num at hpow
  calc
    _ ≤ (Real.exp a)⁻¹ := htail
    _ ≤ (a^2/2)⁻¹ := inv_anti₀ (by positivity) hpow
    _ = _ := by unfold a; field_simp; ring

end DRSelection.Inference
