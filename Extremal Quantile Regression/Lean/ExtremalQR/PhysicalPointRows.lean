import ExtremalQR.PointTransport
import ExtremalQR.PaperAxisEndpoints
open Filter Set MeasureTheory Topology
open scoped Topology ENNReal NNReal CompactlySupported
namespace ExtremalQR.PointProcess.PaperPointAxis
noncomputable section
variable {shape : ℝ → ℝ} {D : Type*} [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]

def row (C : PaperPointAxis shape) (n : ℕ) (z : ℕ → ℝ × D) : VaguePointMeasure (ℝ≥0 × D) :=
  pointOfAtoms {i | i < n ∧ ((z i).1:EReal) ∈ Ico C.lo C.hi} (fun i => ((C.h (z i).1).toNNReal,(z i).2))
    (fun _ _ => (finite_Iio n).subset fun _ h => h.1.1)

theorem row_measurable {Ω : Type*} [MeasurableSpace Ω] [Nonempty D] [SecondCountableTopology D]
    (C : PaperPointAxis shape) (n : ℕ) (Z : ℕ → Ω → ℝ × D) (mz : ∀ i, Measurable (Z i)) :
    Measurable (fun w => C.row n (fun i => Z i w)) := by
  apply measurable_pointOfAtoms
  · exact fun i => (MeasurableSet.const _).inter ((continuous_coe_real_ereal.measurable.comp (mz i).fst) measurableSet_Ico)
  · exact fun i => (ENNReal.measurable_toNNReal.comp (C.continuous.measurable.comp (mz i).fst)).prodMk (mz i).snd

theorem row_agrees (C : PaperPointAxis shape) (n : ℕ) (z : ℕ → ℝ × D)
    (ok : ∀ i < n, C.lo ≤ ((z i).1:EReal)) : C.row n z = empiricalPointMeasure C.toResponsePointChart n z := by
  have eq : {i | i < n ∧ ((z i).1:EReal) ∈ Ico C.lo C.hi} = {i | i < n ∧ C.h (z i).1 ≠ ∞} := by
    ext i
    simp only [mem_setOf_eq,mem_Ico,C.coordinate_finite]
    exact and_congr_right fun hi => and_iff_right (ok i hi)
  unfold row empiricalPointMeasure
  congr 1

def physicalMap (C : PaperPointAxis shape) (mono : StrictMono shape) :
    ℝ≥0 × D ≃ₜ Ico C.lo C.hi × D := (C.homeomorph mono).prodCongr (Homeomorph.refl D)

/-- After transport, each retained atom is at its actual normalized response
and observed mark. The sum retains every multiplicity in the row. -/
theorem row_measure (C : PaperPointAxis shape) (mono : StrictMono shape) (n : ℕ) (z : ℕ → ℝ × D) :
    (transportPoints (C.physicalMap mono) (C.row n z)).measure =
    Measure.sum (fun i => if h : i < n ∧ ((z i).1:EReal) ∈ Ico C.lo C.hi then
      Measure.dirac ((⟨(z i).1,h.2⟩ : Ico C.lo C.hi),(z i).2) else 0) := by
  classical
  let e := C.physicalMap (D := D) mono
  let a := {i | i < n ∧ ((z i).1:EReal) ∈ Ico C.lo C.hi}
  let t := fun i => ((C.h (z i).1).toNNReal,(z i).2)
  change (atomMeasure a t).map e = _
  rw [atomMeasure,Measure.map_sum e.continuous.measurable.aemeasurable]
  apply congrArg Measure.sum
  funext i
  by_cases mem : i ∈ a
  · have h : i < n ∧ ((z i).1:EReal) ∈ Ico C.lo C.hi := mem
    rw [dif_pos h,indicator_of_mem mem,Measure.map_dirac e.continuous.measurable]
    apply congrArg Measure.dirac
    exact Prod.ext (Subtype.ext (C.physical_coordinate mono h.2)) rfl
  · have h : ¬ (i < n ∧ ((z i).1:EReal) ∈ Ico C.lo C.hi) := mem
    rw [dif_neg h,indicator_of_not_mem mem]; simp
end
end ExtremalQR.PointProcess.PaperPointAxis
