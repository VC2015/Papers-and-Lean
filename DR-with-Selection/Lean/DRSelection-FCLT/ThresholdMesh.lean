import GaussianThresholdGrid

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

/-- The M cells have left representatives j/M. The top point is observed
exactly. In particular, an atom at a grid node need not be assigned to either
open bin when bounding oscillations. -/
noncomputable def unitAnchor (m : ℕ) (x : ℝ) : ℝ := if x = 1 then 1 else (⌊x*m⌋₊ : ℝ)/m

theorem unitAnchor_cover {m : ℕ} (hm : 0<m) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x = unitAnchor m x ∨ ∃ j : Fin m, unitAnchor m x = (j.val:ℝ)/m ∧
      x ∈ Ico ((j.val:ℝ)/m) (((j.val:ℝ)+1)/m) := by
  by_cases h : x=1
  · simp [h,unitAnchor]
  have hlt : x<1 := lt_of_le_of_ne hx.2 h
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hfloor := Nat.floor_le (mul_nonneg hx.1 hpos.le)
  have hn : ⌊x*m⌋₊ < m := by
    have hreal : (⌊x*m⌋₊:ℝ) < m := lt_of_le_of_lt hfloor (by simpa using mul_lt_mul_of_pos_right hlt hpos)
    exact_mod_cast hreal
  refine Or.inr ⟨⟨_,hn⟩,by simp [unitAnchor,h],(div_le_iff₀ hpos).2 hfloor,?_⟩
  exact (lt_div_iff₀ hpos).2 (Nat.lt_floor_add_one _)

theorem uniform_mesh_mass_bound {S : Type*} [MeasurableSpace S] (P : Measure S)
    (Y : S → ℝ) {M : ℝ}
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (Y ⁻¹' Ioo l u) ≤ M*(u-l))
    {m : ℕ} (hm : 0 < m) :
    (∑ j : Fin m, (P.real (Y ⁻¹' Ioo ((j.val:ℝ)/m) (((j.val:ℝ)+1)/m)))^2) ≤ M^2/m := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb (j : Fin m) : P.real (Y ⁻¹' Ioo ((j.val:ℝ)/m) (((j.val:ℝ)+1)/m)) ≤ M/m := by
    have hle : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    have h := strips ((j.val:ℝ)/m) (((j.val:ℝ)+1)/m) (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hpos.le) ((div_le_one hpos).2 hle)
    convert h using 1
    ring
  calc
    _ ≤ ∑ _ : Fin m, (M/(m:ℝ))^2 := sum_le_sum fun j _ => pow_le_pow_left₀ measureReal_nonneg (hb j) 2
    _ = _ := by simp; field_simp; ring

theorem exists_fine_uniform_mesh {S : Type*} [MeasurableSpace S] (P : Measure S) (Y : S → ℝ)
    {M C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (Y ⁻¹' Ioo l u) ≤ M*(u-l)) :
    ∃ m : ℕ, 0 < m ∧ C * (∑ j : Fin m, (P.real (Y ⁻¹'
      Ioo ((j.val:ℝ)/m) (((j.val:ℝ)+1)/m)))^2) < κ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C*M^2/κ)
  have hn : 0 < (m:ℝ) := (div_nonneg (mul_nonneg hC (sq_nonneg _)) hκ.le).trans_lt hm
  have hp : 0 < m := by exact_mod_cast hn
  refine ⟨m,hp,(mul_le_mul_of_nonneg_left (uniform_mesh_mass_bound P Y strips hp) hC).trans_lt ?_⟩
  rw [←mul_div_assoc,div_lt_iff₀ hn]
  linarith [((div_lt_iff₀ hκ).mp hm)]

end DRSelection.ThresholdLimit
