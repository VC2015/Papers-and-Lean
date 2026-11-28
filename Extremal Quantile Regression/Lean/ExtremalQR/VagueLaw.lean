import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Compactness.Lindelof
open BoundedContinuousFunction Filter Set MeasureTheory TopologicalSpace Topology
open scoped ENNReal
namespace ExtremalQR.PointProcess
noncomputable section
variable {E I : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HereditarilyLindelofSpace E]

/-- Portmanteau on a basis closed under finite unions. The Lindelöf property
allows arbitrary open events to be exhausted by finite unions of basic events. -/
theorem weak_limit_on_open_basis (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (B : Set (Set E)) (base : IsTopologicalBasis B) (empty : ∅ ∈ B)
    (join : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B)
    (test : ∀ A ∈ B, (Q : Measure E) A ≤ atTop.liminf (fun n => (P n : Measure E) A)) :
    Tendsto P atTop (𝓝 Q) := by
  classical
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  apply tendsto_integral_of_forall_integral_le_liminf_integral
  intro f hf
  apply integral_le_liminf_integral_of_forall_isOpen_measure_le_liminf_measure (f := f) hf
  intro O ho
  choose V hv using fun x : O => base.exists_subset_of_mem_open x.property ho
  obtain ⟨C,hC,cover⟩ := (HereditarilyLindelof_LindelofSets O).elim_countable_subcover V
    (fun i => base.isOpen (hv i).1) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hv _).2.1⟩)
  letI := hC.to_subtype
  let W (s : Finset C) := ⋃ i ∈ s, V i.1
  have bw (s : Finset C) : W s ∈ B := by
    induction s using Finset.induction_on with
    | empty => simpa [W] using empty
    | @insert i s _ ih => simpa only [W, Finset.set_biUnion_insert] using join _ (hv i.1).1 _ ih
  have inc : Monotone W := fun _ _ h => iUnion₂_mono' (fun i hi => ⟨i,h hi,Subset.rfl⟩)
  have sub (s : Finset C) : W s ⊆ O := iUnion₂_subset fun i _ => (hv i.1).2.2
  have all : O = ⋃ s, W s := by
    apply Subset.antisymm _ (iUnion_subset sub)
    intro x hx
    obtain ⟨i,hit⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨hi,hx⟩ := mem_iUnion.mp hit
    let j : C := ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨{j},mem_iUnion₂.mpr ⟨j,Finset.mem_singleton_self _,hx⟩⟩
  calc
    (Q : Measure E) O = ⨆ s, (Q : Measure E) (W s) := (congrArg (fun A => (Q : Measure E) A) all).trans inc.directed_le.measure_iUnion
    _ ≤ _ := iSup_le (fun s => (test _ (bw s)).trans (liminf_le_liminf (Eventually.of_forall
      fun n => (measure_mono (μ := (P n : Measure E)) (sub s)))))

/-- Evaluating finitely many functions at once. For vague convergence
the coordinates are integrals against continuous compactly supported tests. -/
def observe (T : E → I → ℝ) (s : Finset I) (x : E) := fun i : s => T x i.1

omit [MeasurableSpace E] [BorelSpace E] [HereditarilyLindelofSpace E] in
private theorem continuous_observe {T : E → I → ℝ} (c : Continuous T) (s : Finset I) :
    Continuous (observe T s) := continuous_pi fun i => (continuous_apply i.1).comp c

/-- Weak convergence on a hereditarily Lindelöf space with the initial topology
of a family of real tests follows from weak convergence for every finite
vector of tests. This applies to the vague topology on point measures. -/
theorem law_of_finite_tests (T : E → I → ℝ) (ind : IsInducing T) (P : ℕ → ProbabilityMeasure E) (Q : ProbabilityMeasure E)
    (tests : ∀ s : Finset I, Tendsto (fun n => (P n).map (continuous_observe ind.continuous s).measurable.aemeasurable)
      atTop (𝓝 (Q.map (continuous_observe ind.continuous s).measurable.aemeasurable))) :
    Tendsto P atTop (𝓝 Q) := by
  classical
  let B : Set (Set E) := {A | ∃ (s : Finset I) (O : Set (s → ℝ)), IsOpen O ∧ A = observe T s ⁻¹' O}
  have base : IsTopologicalBasis B := by
    let pb := (isTopologicalBasis_pi fun _ : I => (isTopologicalBasis_opens (α := ℝ))).isInducing ind
    apply pb.of_isOpen_of_subset (s' := B) (fun A ⟨s,O,ho,h⟩ => h ▸ ho.preimage (continuous_observe ind.continuous s))
    rintro A ⟨_,⟨U,s,hu,rfl⟩,rfl⟩
    refine ⟨s,univ.pi (fun i : s => U i.1),?_,?_⟩
    · apply isOpen_set_pi
      · exact finite_univ
      · exact fun i _ => hu i.1 i.2
    · ext x
      simp [observe,Set.mem_pi]
  apply weak_limit_on_open_basis P Q B base
  · exact ⟨∅,∅,isOpen_empty,rfl⟩
  · rintro A ⟨s,O,ho,rfl⟩ C ⟨t,U,hu,rfl⟩
    let a (v : (↑(s ∪ t) : Set I) → ℝ) := fun i : s => v ⟨i.1,Finset.mem_union_left t i.2⟩
    let b (v : (↑(s ∪ t) : Set I) → ℝ) := fun i : t => v ⟨i.1,Finset.mem_union_right s i.2⟩
    refine ⟨s ∪ t,a ⁻¹' O ∪ b ⁻¹' U,(ho.preimage ?_).union (hu.preimage ?_),rfl⟩
    · exact continuous_pi fun i => continuous_apply _
    · exact continuous_pi fun i => continuous_apply _
  · rintro A ⟨s,O,ho,rfl⟩
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tests s) ho
    simpa only [ProbabilityMeasure.map_apply' _ _ ho.measurableSet] using h
end
end ExtremalQR.PointProcess
