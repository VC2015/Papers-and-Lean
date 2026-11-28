import ExtremalQR.RegressionArrivalTests

/-! A linear change of time puts the whole closed hinge window strictly
inside the unit interval used for the count partitions. Its marginal
intensity bound follows from Lebesgue length even when a grid cell meets
an endpoint of the Poisson window. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

def gridTime {D : Type*} (T : ℝ) (z : ℝ × D) : ℝ := (z.1+2)/(T+3)

theorem grid_window_within {D : Type*} {T : ℝ} (ht : 0 < T) :
    Icc (-1) T ×ˢ (univ : Set D) ⊆ gridTime T ⁻¹' Ioc 0 1 := by
  intro z h
  have h0 := h.1.1
  have h1 := h.1.2
  change 0 < (z.1+2)/(T+3) ∧ (z.1+2)/(T+3) ≤ 1
  exact ⟨div_pos (by linarith) (by linarith), (div_le_iff₀ (by linarith : 0 < T+3)).mpr (by linarith)⟩

theorem grid_time_intensity {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {T : ℝ} (hT : 0 < T) {a b : ℝ} (hab : a ≤ b) :
    T*(windowLocation ν 0 T).real (gridTime T ⁻¹' Ioc a b) ≤ (T+3)*(b-a) := by
  let L := a*(T+3)-2
  let U := b*(T+3)-2
  have slope : 0 < T+3 := by linarith
  have order : L ≤ U := sub_le_sub_right (mul_le_mul_of_nonneg_right hab slope.le) _
  have slab : gridTime T ⁻¹' Ioc a b = Ioc L U ×ˢ (univ : Set D) := by
    ext z
    change (a < (z.1+2)/(T+3) ∧ (z.1+2)/(T+3) ≤ b) ↔ (L < z.1 ∧ z.1 ≤ U) ∧ z.2 ∈ univ
    simp only [mem_univ,and_true,lt_div_iff₀ slope,div_le_iff₀ slope,L,U]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [slab,windowLocation,measureReal_prod_prod,measureReal_univ_eq_one,mul_one,
    measureReal_def,cond_apply measurableSet_Ioc,ENNReal.toReal_mul,ENNReal.toReal_inv,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hT.le,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
  have bound := measureReal_mono (μ := (volume : Measure ℝ)) (inter_subset_right (s := Ioc 0 T) (t := Ioc L U))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    _ ≤ volume.real (Ioc L U) := bound
    _ = _ := by rw [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr order)]; dsimp [U,L]; ring

end
end ExtremalQR.PointProcess
