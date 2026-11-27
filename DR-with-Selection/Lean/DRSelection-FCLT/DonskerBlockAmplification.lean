import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! A possibly nonmeasurable bad event on each independent block can be
replaced by its measurable hull for the probability of their union. -/
open Set Finset MeasureTheory
noncomputable section
namespace DRSelection.DonskerMultiplier
variable {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]

/-- A single cylinder has the correct outer probability even if its base
is nonmeasurable. -/
theorem product_eval_outer (k : ℕ) (i : Fin k) (A : Set S) :
    Measure.pi (fun _ : Fin k => P) ((Function.eval i) ⁻¹' A) = P A := by
  classical
  rw [← univ_pi_update_univ, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- Exact independent-block amplification for an arbitrary bad set. Here
`S` can itself be a vector of observations; only the product law of the
blocks is used. -/
theorem iid_block_outer_amplification (k : ℕ) (A : Set S) :
    (Measure.pi (fun _ : Fin k => P)).real {x | ∃ i : Fin k, x i ∈ A} =
      1 - (1-P.real A)^k := by
  classical
  let ν := Measure.pi (fun _ : Fin k => P)
  let B := {x : Fin k → S | ∃ i, x i ∈ A}
  let H := toMeasurable ν B
  let C := toMeasurable P A
  let U := {x : Fin k → S | ∃ i, x i ∈ C}
  have mC : MeasurableSet C := measurableSet_toMeasurable _ _
  have mH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hAC : A ⊆ C := subset_toMeasurable _ _
  have hBH : B ⊆ H := subset_toMeasurable _ _
  have hU : B ⊆ U := by rintro x ⟨i,hi⟩; exact ⟨i,hAC hi⟩
  have cyl (i : Fin k) : ∀ᵐ x ∂ν, x i ∈ C → x ∈ H := by
    let D : Set (Fin k → S) := (Function.eval i) ⁻¹' C
    have eqD : ν.real D = ν.real ((Function.eval i) ⁻¹' A) := by
      simp only [D,ν,measureReal_def,product_eval_outer,C,measure_toMeasurable]
    have mono : ν.real D ≤ ν.real (D ∩ H) := by
      rw [eqD]
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      exact ⟨hAC hx,hBH ⟨i,hx⟩⟩
    have nul : ν.real (D \ H) = 0 := by
      have h := measureReal_inter_add_diff (μ:=ν) (s:=D) mH (measure_ne_top _ _)
      linarith [measureReal_nonneg (μ:=ν) (s:=D \ H)]
    rw [ae_iff]
    have heq : {x : Fin k → S | ¬ (x i ∈ C → x ∈ H)} = D \ H := by
      ext x
      simp [D]
    rw [heq]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp nul
  have hull : ν U = ν B := by
    apply le_antisymm _ (measure_mono hU)
    rw [←measure_toMeasurable (μ:=ν) B]
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr cyl] with x hx
    rintro ⟨i,hi⟩
    exact hx i hi
  have neg : Uᶜ = Set.pi univ (fun _ : Fin k => Cᶜ) := by
    ext x
    simp [U,Set.mem_pi]
  have mUc : MeasurableSet Uᶜ := by rw [neg]; exact MeasurableSet.pi (countable_univ) (fun _ _ => mC.compl)
  have pr : ν.real Uᶜ = (1-P.real A)^k := by
    rw [neg]
    simp only [ν,measureReal_def,Measure.pi_pi, Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    change (P.real Cᶜ)^k = _
    rw [measureReal_compl mC,measureReal_univ_eq_one]
    simp [C,measureReal_def]
  have comp := measureReal_add_measureReal_compl (μ:=ν) mUc
  rw [compl_compl,measureReal_univ_eq_one,pr] at comp
  change ν.real B = _
  have eq : ν.real U = ν.real B := congrArg ENNReal.toReal hull
  linarith

end DRSelection.DonskerMultiplier
