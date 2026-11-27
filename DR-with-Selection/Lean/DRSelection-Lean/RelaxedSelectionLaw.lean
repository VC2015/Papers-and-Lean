import RelaxedSelectionRegion
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! A completed pair of threshold tables defines a population probability law
for a binary instrument, the latent outcome indicator, and selection. The
instrument distribution may be fixed at any two strictly positive masses. -/
open Set MeasureTheory
open DRSelection.Classification DRSelection.Observed
noncomputable section
namespace DRSelection.Relaxed

noncomputable abbrev Observation := Bool × Bool × Bool

noncomputable def instrument (o : Observation) := o.1
noncomputable def lowerEvent : Set Observation := {o | o.2.1 = true}
noncomputable def selectedEvent : Set Observation := {o | o.2.2 = true}

private theorem table_sum (t : Table) : (∑ i : Bool, ∑ j : Bool, t.mass i j) = 1 := by
  simpa only [Fintype.sum_bool] using (show
    (t.mass true true + t.mass true false) + (t.mass false true + t.mass false false) = 1 by
    linarith [t.total])

private theorem weight_sum (w : Bool → ℝ) (hw : w true + w false = 1) (t : Bool → Table) :
    (∑ o : Observation, w o.1 * (t o.1).mass o.2.1 o.2.2) = 1 := by
  simp only [Fintype.sum_prod_type,←Finset.mul_sum,Fintype.sum_bool]
  rw [←add_assoc,←add_assoc, (t true).total, (t false).total, mul_one, mul_one]
  exact hw

/-- The probability assigned to an atom is its instrument probability times
the corresponding conditional cell mass. -/
noncomputable def population (w : Bool → ℝ) (hw : ∀ z, 0 < w z) (hw1 : w true + w false = 1)
    (t : Bool → Table) : PMF Observation :=
  PMF.ofFintype (fun o => ENNReal.ofReal (w o.1 * (t o.1).mass o.2.1 o.2.2)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw _).le ((t _).nonneg _ _)),
      weight_sum w hw1 t,ENNReal.ofReal_one])

private theorem mass_event (w : Bool → ℝ) (hw : ∀ z, 0 < w z) (hw1 : w true + w false = 1)
    (t : Bool → Table) (A : Set Observation) [DecidablePred (· ∈ A)] :
    (population w hw hw1 t).toMeasure.real A =
      ∑ o : Observation, if o ∈ A then w o.1 * (t o.1).mass o.2.1 o.2.2 else 0 := by
  have hm : MeasurableSet A := A.toFinite.measurableSet
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ _ hm,
    PMF.toOuterMeasure_apply_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ A
    · simp [hi,population,ENNReal.toReal_ofReal (mul_nonneg (hw _).le ((t _).nonneg _ _))]
    · simp [hi]
  · intro i _
    by_cases hi : i ∈ A <;> simp [hi,population]

theorem population_cell (w : Bool → ℝ) (hw : ∀ z, 0 < w z) (hw1 : w true + w false = 1)
    (t : Bool → Table) (z : Bool) :
    (population w hw hw1 t).toMeasure.real (cell instrument z) = w z := by
  classical
  rw [mass_event]
  have hs := (t z).total
  cases z <;> simp [Fintype.sum_prod_type,Fintype.sum_bool,cell,instrument] at * <;>
    linear_combination (w _) * hs

/-- Conditioning the population law on the instrument recovers all three
threshold probabilities simultaneously. -/
theorem population_conditional (w : Bool → ℝ) (hw : ∀ z, 0 < w z) (hw1 : w true + w false = 1)
    (t : Bool → Table) (z : Bool) :
    let P := (population w hw hw1 t).toMeasure
    cond P lowerEvent (cell instrument z) = (t z).lower ∧
    cond P selectedEvent (cell instrument z) = (t z).selected ∧
    cond P (lowerEvent ∩ selectedEvent) (cell instrument z) = (t z).joint := by
  classical
  dsimp only
  simp only [DRSelection.Observed.cond,population_cell,div_eq_iff (hw z).ne']
  cases z <;> refine ⟨?_,?_,?_⟩ <;> rw [mass_event] <;>
    simp [Fintype.sum_prod_type,Fintype.sum_bool,cell,instrument,lowerEvent,selectedEvent,
      Table.lower,Table.selected,Table.joint] <;> ring

/-- Existence of an actual probability law giving the observed threshold
table and all of the claimed latent parameters. -/
noncomputable def populationRegion (w p q : Bool → ℝ) (restriction : (Bool → ℝ) → Prop) : Set Parameter :=
  {x | restriction x.2 ∧ ∃ law : PMF Observation, ∀ z,
    law.toMeasure.real (cell instrument z) = w z ∧
    cond law.toMeasure lowerEvent (cell instrument z) = margin x.1 ∧
    cond law.toMeasure selectedEvent (cell instrument z) = p z ∧
    cond law.toMeasure (lowerEvent ∩ selectedEvent) (cell instrument z) = q z ∧
    x.2 z ∈ Icc (-1 : ℝ) 1 ∧
    moment x.1 (normalScore (cond law.toMeasure selectedEvent (cell instrument z))) (x.2 z) =
      cond law.toMeasure (lowerEvent ∩ selectedEvent) (cell instrument z)}

theorem population_region_eq (w p q : Bool → ℝ) (hw : ∀ z, 0 < w z) (hw1 : w true + w false = 1)
    (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1) (restriction : (Bool → ℝ) → Prop) :
    populationRegion w p q restriction = equationRegion p q ∩ {x | restriction x.2} := by
  ext x
  constructor
  · rintro ⟨hr,law,h⟩
    refine ⟨fun z => ?_,hr⟩
    obtain ⟨_,_,d,j,rz,e⟩ := h z
    exact ⟨rz,by rwa [d,j] at e⟩
  · intro hx
    rw [←attainable_eq p q hp restriction] at hx
    obtain ⟨hr,t,ht⟩ := hx
    refine ⟨hr,population w hw hw1 t,fun z => ?_⟩
    obtain ⟨lo,sel,j⟩ := population_conditional w hw hw1 t z
    obtain ⟨low,mS,mJ,rz,e⟩ := ht z
    exact ⟨population_cell w hw hw1 t z,lo.trans low,sel.trans mS,j.trans mJ,rz,by rwa [sel,j]⟩

end DRSelection.Relaxed
