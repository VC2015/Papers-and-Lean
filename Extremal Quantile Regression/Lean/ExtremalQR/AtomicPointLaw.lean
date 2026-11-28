import ExtremalQR.AtomicPointMeasure
import Mathlib.MeasureTheory.Function.Floor
open Filter Set MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]

def compactOpenBasis (E : Type*) [TopologicalSpace E] : Set (Set E) :=
  {U | IsOpen U ∧ IsCompact (closure U)}

theorem relatively_compact_open_basis [LocallyCompactSpace E] : IsTopologicalBasis (compactOpenBasis E) := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
  intro x U hx hu
  obtain ⟨K,hc,mem,sub⟩ := exists_compact_subset hu hx
  exact ⟨interior K,⟨isOpen_interior,hc.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hc.isClosed)⟩,mem,interior_subset.trans sub⟩

theorem compactOpenBasis_union (U V : Set E) (h : U ∈ compactOpenBasis E) (k : V ∈ compactOpenBasis E) :
    U ∪ V ∈ compactOpenBasis E := ⟨h.1.union k.1,by rw [closure_union]; exact h.2.union k.2⟩

theorem vague_lindelof [Nonempty E] [LocallyCompactSpace E] [SecondCountableTopology E] :
    HereditarilyLindelofSpace (VaguePointMeasure E) :=
  vague_hereditarily_lindelof (compactOpenBasis E) relatively_compact_open_basis (fun _ h => h.2)
    (fun U hu V hv => compactOpenBasis_union U V hu hv)

theorem measurable_vague_of_counts [Nonempty E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → VaguePointMeasure E)
    (counts : ∀ U ∈ compactOpenBasis E, Measurable (fun w => (X w).count U)) : Measurable X := by
  classical
  obtain ⟨D,cnt,base,sub,join⟩ := countable_union_basis (compactOpenBasis E) relatively_compact_open_basis
    (fun U hu V hv => compactOpenBasis_union U V hu hv)
  letI := cnt.to_subtype
  have inc (U : Set E) (h : U ∈ D) : U ∈ compactOpenBasis E := by
    rcases sub U h with rfl|hh
    · exact ⟨isOpen_empty,by simp⟩
    · exact hh
  let L := fun w => (⟨X w⟩ : CountCoordinates D)
  have ml : Measurable L := by
    change @Measurable _ _ _ (@borel _ (TopologicalSpace.induced CountCoordinates.counts _)) L
    rw [borel_comap,← (BorelSpace.measurable_eq (α := D → ℝ))]
    have mc : Measurable (fun w (i : D) => ((X w).count i.1:ℝ)) := measurable_pi_lambda _ fun i =>
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (counts i.1 (inc i.1 i.2))
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    exact mc.comap_le
  exact (CountCoordinates.continuous_point base (fun A h => (inc A h).2) join).measurable.comp ml

theorem measurable_pointOfAtoms [Nonempty E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (a : Ω → Set ι) (z : ι → Ω → E)
    (ma : ∀ i, MeasurableSet {w | i ∈ a w}) (mz : ∀ i, Measurable (z i))
    (lf : ∀ w K, IsCompact K → (a w ∩ (fun i => z i w) ⁻¹' K).Finite) :
    Measurable (fun w => pointOfAtoms (a w) (fun i => z i w) (lf w)) := by
  classical
  apply measurable_vague_of_counts
  intro U h
  let b := fun i => {w | i ∈ a w ∧ z i w ∈ U}
  have mb (i) : MeasurableSet (b i) := (ma i).inter ((mz i) h.1.measurableSet)
  have m := Measurable.ennreal_tsum (fun i => (measurable_const (a := (1:ℝ≥0∞))).indicator (mb i))
  have eq (w) : atomMeasure (a w) (fun i => z i w) U = ∑' i, (b i).indicator (fun _ => (1:ℝ≥0∞)) w := by
    rw [atomMeasure_apply _ _ _ h.1.measurableSet]
    exact tsum_congr fun i => by simp only [indicator_apply]; rfl
  simp only [VaguePointMeasure.count,Measure.real,pointOfAtoms,eq]
  exact Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp m)
end
end ExtremalQR.PointProcess
