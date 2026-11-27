import RelaxedSelectionRegion
import IndicatorCorrelation

/-! Other observed outcome values can tighten a single-threshold bound.
At a fixed threshold the two instrument cells need only agree on a single
outcome probability. A common distribution for the full outcome must also
dominate each selected subdistribution atom by atom. -/
open Set
open DRSelection.Classification DRSelection.Gaussian DRSelection.Observed
noncomputable section
namespace DRSelection.Relaxed

/-- For any extended outcome score, restricting the cell correlation to
`[0,1]` replaces the lower Fréchet bound by the independence probability. -/
theorem nonnegative_cell_iff (s : Score) {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    (∃ r, (s,r) ∈ cellSet p q ∧ 0 ≤ r) ↔
       margin s * p ≤ q ∧ q ≤ min (margin s) p := by
  have zero : moment s (normalScore p) 0 = margin s * p := by
    cases s <;> simp [moment,margin,curve_zero,normalScore_spec hp]
  have one : moment s (normalScore p) 1 = min (margin s) p := by
    cases s <;> simp [moment,margin,curve_one,normalScore_spec hp,hp.1.le,hp.2.le]
  have cont : Continuous (moment s (normalScore p)) := by
    cases s <;> first | exact continuous_const | exact curve_continuous _ _
  have mono : MonotoneOn (moment s (normalScore p)) (Icc (-1:ℝ) 1) := by
    cases s <;> first | exact fun _ _ _ _ _ => le_rfl | exact (curve_strictMonoOn _ _).monotoneOn
  constructor
  · rintro ⟨r,⟨hr,he⟩,h0⟩
    rw [←zero,←one,←he]
    exact ⟨mono (by norm_num [mem_Icc]) hr h0,
      mono hr (by norm_num [mem_Icc]) hr.2⟩
  · intro h
    rw [←zero,←one] at h
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc zero_le_one cont.continuousOn h
    exact ⟨r,⟨⟨(by norm_num : (-1:ℝ) ≤ 0).trans hr.1,hr.2⟩,he⟩,hr.1⟩

namespace DiscreteExample

/-- In the first cell the selected lower outcomes all take value 0. In the
second they all take value 1. Both cells also select some outcomes of value 2. -/
noncomputable def observedMass (z : Bool) : Fin 3 → ℝ :=
  if z then ![0,1/5,3/10] else ![1/5,0,1/5]

noncomputable def commonOutcome : Fin 3 → ℝ := ![1/5,1/5,3/5]

noncomputable def propensity (z : Bool) := ∑ i, observedMass z i
noncomputable def below (z : Bool) := observedMass z 0 + observedMass z 1

/-- This probability mass function for the outcome is compatible with all
the observed atoms. The residual mass is assigned to the unselected. -/
theorem compatible :
    (∑ i, commonOutcome i) = 1 ∧
    (∀ z i, 0 ≤ observedMass z i ∧ observedMass z i ≤ commonOutcome i) ∧
    propensity false < propensity true := by
  refine ⟨by norm_num [commonOutcome,Fin.sum_univ_succ],?_,?_⟩
  · intro z i
    fin_cases i <;> cases z <;> norm_num [observedMass,commonOutcome]
  · norm_num [propensity,observedMass,Fin.sum_univ_succ]

/-- Matching the two thresholded samples permits lower-outcome probability
3/10 even with nonnegative sorting in both cells. Matching the full observed
atom masses and imposing outcome exclusion requires at least 2/5. -/
theorem threshold_bounds_can_be_strict :
    (∃ x : Parameter, margin x.1 = 3/10 ∧ x ∈ equationRegion propensity below ∧ positive x.2) ∧
    (∀ f : Fin 3 → ℝ, (∀ z i, observedMass z i ≤ f i) → 2/5 ≤ f 0 + f 1) := by
  obtain ⟨s,hs⟩ := margin_surjective (u:=3/10) (by norm_num [mem_Icc])
  have hx (z : Bool) : ∃ r, (s,r) ∈ cellSet (propensity z) (below z) ∧ 0 ≤ r := by
    apply (nonnegative_cell_iff s (by cases z <;> norm_num [propensity,observedMass,Fin.sum_univ_succ,mem_Ioo])).mpr
    rw [hs]
    cases z <;> norm_num [propensity,below,observedMass,Fin.sum_univ_succ]
  choose r hr using hx
  refine ⟨⟨(s,r),hs,fun z => (hr z).1,le_min (hr false).2 (hr true).2⟩,?_⟩
  intro f h
  have lo := h false 0
  have hi := h true 1
  norm_num [observedMass] at lo hi
  linarith

end DiscreteExample
end DRSelection.Relaxed
