import ExtremalQR.LemmaNineFour
open Filter Set MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {E ι : Type*} [Countable ι] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]

/-- Select the atoms indexed by a set of labels. Multiplicities are retained. -/
def atomMeasure (a : Set ι) (z : ι → E) : Measure E :=
  Measure.sum (fun i => a.indicator (fun j => Measure.dirac (z j)) i)

theorem atomMeasure_apply (a : Set ι) (z : ι → E) (U : Set E) (mU : MeasurableSet U) :
    atomMeasure a z U = ∑' i, (a ∩ z ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞)) i := by
  classical
  rw [atomMeasure,Measure.sum_apply _ mU]
  apply tsum_congr
  intro i
  by_cases ha : i ∈ a <;> by_cases hz : z i ∈ U <;> simp [ha,hz,Measure.dirac_apply' _ mU]

/-- Build a vague point measure from a locally finite labelled collection. -/
def pointOfAtoms (a : Set ι) (z : ι → E)
    (lf : ∀ K : Set E, IsCompact K → (a ∩ z ⁻¹' K).Finite) : VaguePointMeasure E where
  measure := atomMeasure a z
  onCompact K hc := by
    classical
    let s := (lf K hc).toFinset
    let e := (Fintype.equivFin s).symm
    refine ⟨_,fun i => z (e i),fun i => ((lf K hc).mem_toFinset.mp (e i).2).2,?_⟩
    ext U hu
    rw [Measure.restrict_apply hu,atomMeasure_apply _ _ _ (hu.inter hc.measurableSet),Measure.finset_sum_apply]
    let v := fun i : ι => (a ∩ z ⁻¹' (U ∩ K)).indicator (fun _ => (1:ℝ≥0∞)) i
    change (∑' i, v i) = _
    rw [tsum_eq_sum (s := s)]
    · rw [← Finset.sum_coe_sort s,← e.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      have mem := (lf K hc).mem_toFinset.mp (e i).2
      by_cases hz : z (e i) ∈ U <;> simp [v,mem.1,mem.2,hz,Measure.dirac_apply' _ hu]
    · intro i hi
      exact Set.indicator_of_not_mem (fun h => hi ((lf K hc).mem_toFinset.mpr ⟨h.1,h.2.2⟩)) _

theorem pointOfAtoms_count (a : Set ι) (z : ι → E) (lf) (U : Set E) (mU : MeasurableSet U)
    (fin : (a ∩ z ⁻¹' U).Finite) :
    (pointOfAtoms a z lf).count U = fin.toFinset.card := by
  classical
  let s := fin.toFinset
  have h : atomMeasure a z U = (s.card:ℝ≥0∞) := by
    rw [atomMeasure_apply a z U mU,tsum_eq_sum (s := s)]
    · simp [s,Finset.sum_congr rfl (fun i (hi : i ∈ fin.toFinset) => Set.indicator_of_mem (fin.mem_toFinset.mp hi) _)]
    · intro i hi
      exact Set.indicator_of_not_mem (fun mem => hi (fin.mem_toFinset.mpr mem)) _
  simpa [VaguePointMeasure.count,measureReal_def,pointOfAtoms,h,s]

end
end ExtremalQR.PointProcess
