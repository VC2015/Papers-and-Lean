import ExtremalQR.ContinuityClassVoid
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Approximate the arbitrary measurable design cells of the count argument
by finite unions from the design basis chosen in Remark 9.1. -/
open Set MeasureTheory Filter
open scoped Topology ENNReal symmDiff
namespace ExtremalQR.PointProcess

theorem approximate_mark_by_basis {D : Type*} [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]
    {B : Set (Set D)} (base : TopologicalSpace.IsTopologicalBasis B)
    {S : Set D} (ms : MeasurableSet S) {ε : ℝ} (he : 0 < ε) :
    ∃ t : Finset (Set D), (∀ U ∈ t, U ∈ B) ∧ μ.real (S ∆ ⋃ U ∈ t, U) < ε := by
  classical
  let d := ENNReal.ofReal (ε/2)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε/2)).ne'
  obtain ⟨K,hKS,hK,smallK⟩ := ms.exists_isCompact_diff_lt (measure_ne_top μ S) hd
  obtain ⟨O,hSO,hO,_,smallO⟩ := ms.exists_isOpen_diff_lt (measure_ne_top μ S) hd
  let A := {U ∈ B | U ⊆ O}
  have cover : K ⊆ ⋃ U ∈ A, U := by
    intro x hx
    obtain ⟨U,inB,inside,sub⟩ := base.exists_subset_of_mem_open (hSO (hKS hx)) hO
    exact mem_iUnion₂.mpr ⟨U,⟨inB,sub⟩,inside⟩
  obtain ⟨ts,ht,fin,covered⟩ := hK.elim_finite_subcover_image (c := id) (fun U h => base.isOpen h.1) cover
  let t := fin.toFinset
  have ht' {U} (h : U ∈ t) : U ∈ A := ht (fin.mem_toFinset.mp h)
  have covered' : K ⊆ ⋃ U ∈ t, U := by simpa [t] using covered
  let C := ⋃ U ∈ t, U
  have sub : C ⊆ O := iUnion₂_subset fun U h => (ht' h).2
  have enclosed : S ∆ C ⊆ (S \ K) ∪ (O \ S) := by
    intro x hx
    rcases mem_symmDiff.mp hx with ⟨hs,hc⟩ | ⟨hc,hs⟩
    · exact Or.inl ⟨hs,fun hk => hc (covered' hk)⟩
    · exact Or.inr ⟨sub hc,hs⟩
  have small {A : Set D} (h : μ A < d) : μ.real A < ε/2 := by
    simpa [Measure.real,d,ENNReal.toReal_ofReal (by positivity : 0 ≤ ε/2)] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ A) ENNReal.ofReal_ne_top).mpr h
  exact ⟨t,fun _ h => (ht' h).1,(measureReal_mono (μ := μ) enclosed).trans_lt
    ((measureReal_union_le _ _).trans_lt (by linarith [small smallK,small smallO]))⟩

end ExtremalQR.PointProcess
