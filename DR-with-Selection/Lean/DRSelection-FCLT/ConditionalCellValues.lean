import ObservedCellOptimality

open Set MeasureTheory ProbabilityTheory Classical
open scoped ProbabilityTheory
noncomputable section
namespace DRSelection.Model
variable {W : Type*} [MeasurableSpace W]

noncomputable def cellValue (D : Set W) (Y : W → ℝ) (y : ℝ) (m : Fin 3 → ℝ) (w : W) :=
  if w ∈ D then (if Y w ≤ y then m 0 else m 1) else m 2

/-- Integrating an arbitrary score moment row requires only the three
conditional masses. The values may be products of scores or Hessian entries. -/
theorem integrate_cellValue (Q : Measure W) [IsProbabilityMeasure Q] (D : Set W) (hD : MeasurableSet D)
    (Y : W → ℝ) (hY : Measurable Y) (y : ℝ) (ix : Index) (m : Fin 3 → ℝ)
    (sel : Q.real D = probability .selected ix)
    (below : Q.real (D ∩ Y ⁻¹' Iic y) = probability .below ix) :
    (∫ w, cellValue D Y y m w ∂Q) = probability .below ix * m 0 + probability .above ix * m 1 +
      probability .unselected ix * m 2 := by
  let B := D ∩ Y ⁻¹' Iic y
  have mb : MeasurableSet B := hD.inter (hY measurableSet_Iic)
  have above : Q.real (D \ B) = probability .above ix := by
    rw [measureReal_diff (show B ⊆ D from inter_subset_left) mb,sel,below]
    change Gaussian.Phi ix.2.1 - (Gaussian.Phi ix.2.1 - upperCell ix) = upperCell ix
    ring
  have no : Q.real Dᶜ = probability .unselected ix := by
    rw [measureReal_compl hD,measureReal_univ_eq_one,sel]; rfl
  let f₀ := B.indicator (fun _ => m 0)
  let f₁ := (D \ B).indicator (fun _ => m 1)
  let f₂ := Dᶜ.indicator (fun _ => m 2)
  have i₀ : Integrable f₀ Q := (integrable_const _).indicator mb
  have i₁ : Integrable f₁ Q := (integrable_const _).indicator (hD.diff mb)
  have i₂ : Integrable f₂ Q := (integrable_const _).indicator hD.compl
  have eq : cellValue D Y y m = (f₀+f₁)+f₂ := by
    funext w
    by_cases ds : w ∈ D <;> by_cases hy : Y w ≤ y <;>
      simp [B,cellValue,f₀,f₁,f₂,Set.indicator_apply,ds,hy]
  rw [eq,integral_add' (i₀.add i₁) i₂,integral_add' i₀ i₁]
  simp only [f₀,f₁,f₂,integral_indicator_const _ mb,integral_indicator_const _ (hD.diff mb),
    integral_indicator_const _ hD.compl,above,no,smul_eq_mul]
  rw [show Q.real B = probability .below ix from below]

theorem integrate_binaryValue (Q : Measure W) [IsProbabilityMeasure Q]
    (D : Set W) (hD : MeasurableSet D) (p sel uns : ℝ) (mass : Q.real D = p) :
    (∫ w, (if w ∈ D then sel else uns) ∂Q) = p*sel+(1-p)*uns := by
  let f₁ := D.indicator (fun _ => sel)
  let f₂ := Dᶜ.indicator (fun _ => uns)
  have eq : (fun w => if w ∈ D then sel else uns) = f₁+f₂ := by
    funext w
    by_cases hw : w ∈ D <;> simp [hw,f₁,f₂,Set.indicator_apply]
  rw [eq,integral_add' ((integrable_const _).indicator hD) ((integrable_const _).indicator hD.compl)]
  simp [f₁,f₂,hD,integral_indicator_const,measureReal_compl hD,mass]

end DRSelection.Model
