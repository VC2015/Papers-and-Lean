import ExtremalQR.PaperPointAxis
open Filter Set MeasureTheory Topology
open scoped Topology NNReal ENNReal
namespace ExtremalQR.PointProcess.PaperPointAxis
noncomputable section
variable {shape : ℝ → ℝ} (C : PaperPointAxis shape)

theorem below_coordinate {u : ℝ} (below : (u:EReal) ≤ C.lo) : C.h u = 0 := by
  apply le_antisymm _ zero_le'
  have h : Tendsto (fun s => ENNReal.ofReal (Real.exp s)) atBot (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_exp_atBot
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds h
  intro s
  rw [← C.inverse_chart]
  exact C.mono (by exact_mod_cast (below.trans (C.interior_at s).1.le))

theorem above_coordinate {u : ℝ} (above : C.hi ≤ (u:EReal)) : C.h u = ∞ := by
  apply top_unique
  apply le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_exp_atTop) tendsto_const_nhds
  intro s
  change ENNReal.ofReal (Real.exp s) ≤ _
  rw [← C.inverse_chart]
  exact C.mono (by exact_mod_cast ((C.interior_at s).2.le.trans above))

theorem coordinate_finite {u : ℝ} : C.h u ≠ ∞ ↔ (u:EReal) < C.hi := by
  constructor
  · exact fun fin => lt_of_not_ge fun large => fin (C.above_coordinate large)
  · intro lt
    rcases le_or_gt (u:EReal) C.lo with low|high
    · simp [C.below_coordinate low]
    obtain ⟨v,eq⟩ := C.onto_interior _ ⟨high,lt⟩
    rw [← EReal.coe_eq_coe_iff.mp eq,C.inverse_chart]
    exact ENNReal.ofReal_ne_top

theorem physical_coordinate (mono : StrictMono shape) {u : ℝ} (inside : (u:EReal) ∈ Ico C.lo C.hi) :
    ((C.homeomorph mono (C.h u).toNNReal).val : EReal) = u := by
  rcases eq_or_lt_of_le inside.1 with eq|strict
  · rw [C.below_coordinate eq.ge,ENNReal.toNNReal_zero,C.homeomorph_zero,eq]
  obtain ⟨s,hs⟩ := C.onto_interior _ ⟨strict,inside.2⟩
  rw [← EReal.coe_eq_coe_iff.mp hs,C.inverse_chart]
  exact (C.homeomorph_positive mono _ (Real.exp_pos s)).trans (by rw [Real.log_exp])
end
end ExtremalQR.PointProcess.PaperPointAxis
