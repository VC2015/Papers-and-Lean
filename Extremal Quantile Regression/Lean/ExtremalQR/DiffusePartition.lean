import ExtremalQR.MeyerPointProcess
import Mathlib.MeasureTheory.Measure.Regular
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess
noncomputable section
/-- A compact window of a diffuse Radon measure admits a finite
measurable partition whose largest cell mass is arbitrarily small.
No assumption about densities or Euclidean coordinates is needed. -/
theorem diffuse_compact_partition {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] (m : Measure E) [NoAtoms m] [m.OuterRegular] [IsFiniteMeasureOnCompacts m]
    (K : Set E) (compact : IsCompact K) (δ : ℝ) (pos : 0 < δ) :
    ∃ (n : ℕ) (C : Fin n → Set E), (∀ i, MeasurableSet (C i) ∧ C i ⊆ K ∧ m.real (C i) ≤ δ) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ (⋃ i, C i) = K ∧ ∑ i, m.real (C i) = m.real K := by
  classical
  choose U sub openU small using fun x : E => ({x}:Set E).exists_isOpen_lt_of_lt (μ := m) (ENNReal.ofReal δ)
    (by simpa using ENNReal.ofReal_pos.mpr pos)
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover U openU (fun x _ => mem_iUnion.mpr ⟨x,sub x (mem_singleton x)⟩)
  let e := (Fintype.equivFin s).symm
  let V := fun i => K ∩ U (e i)
  let C := disjointed V
  have mV (i) : MeasurableSet (V i) := compact.measurableSet.inter (openU _).measurableSet
  have mC (i) : MeasurableSet (C i) := disjointedRec (fun _ _ h => h.diff (mV _)) (mV i)
  have inc (i) := (disjointed_subset V i).trans inter_subset_left
  have all : (⋃ i, C i) = K := by
    rw [show (⋃ i, C i) = ⋃ i, V i from iUnion_disjointed]
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,h⟩
      exact h.1
    · intro hx
      obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp (cover hx)
      exact mem_iUnion.mpr ⟨e.symm ⟨j,hj⟩,hx,by simpa using hit⟩
  refine ⟨_,C,fun i => ⟨mC i,inc i,?_⟩,disjoint_disjointed V,all,?_⟩
  · have mu := (measure_mono (disjointed_subset V i |>.trans inter_subset_right) : m (C i) ≤ m (U (e i)))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (mu.trans (small _).le)).trans_eq (ENNReal.toReal_ofReal pos.le)
  · rw [← all]
    exact (measureReal_iUnion_fintype (μ := m) (disjoint_disjointed V) mC (fun i => (measure_mono (inc i)).trans_lt compact.measure_lt_top |>.ne)).symm
end
end ExtremalQR.PointProcess
