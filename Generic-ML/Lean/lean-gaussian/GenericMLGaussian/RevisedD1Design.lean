import GenericMLGaussian.RevisedD1Row
import GenericMLGaussian.PaperJDesign

/-! On regular training values, the iid evaluation kernel gives the singleton
block experiment in Appendix J. Outside that event any measurable version of
the reported statistic may be used. -/
open Filter Finset Set MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace GenericML.RevisedD1
open GaussianOLS GaussianOLSMoments MatrixStudentization
noncomputable section
variable {d : ℕ} {c C : ℝ} {ι U : Type*} {l : Filter ι} {H : ι → Type*}
  [MeasurableSpace U] [∀ i, MeasurableSpace (H i)]
  (n : ι → ℕ) (grow : Tendsto n l atTop)
  (P : ι → Measure U) [∀ i, IsProbabilityMeasure (P i)]
  (μ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (μ i)]
  (f : ∀ i, H i × U → Obs d) (mf : ∀ i, Measurable (f i))
  (reg : ∀ i, Set (H i)) (mreg : ∀ i, MeasurableSet (reg i))
  (regular : ∀ p > 0, ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ p)

def learnedDesign : BlockPaper.Design ι l where
  H := H
  X := fun i => rowSample d (n i)
  μ := μ
  κ := fun i => learnedRowsKernel (P i) (n i) (f i)
  markov := fun i => learnedRowsKernel_markov _ (mf i)
  reg := fun i => if 0 < n i then reg i else ∅
  mreg := by intro i; split <;> simp [mreg]
  regular := by
    intro p hp
    filter_upwards [regular p hp, grow.eventually (eventually_gt_atTop 0)] with i h hi
    simpa [hi] using h
  g := fun i _ => n i
  mg := fun _ => measurable_const
  grow := by
    intro N p hp
    filter_upwards [grow.eventually (eventually_ge_atTop N)] with i hi
    simp [not_lt.mpr hi,hp.le]

theorem represents {E : Type*} [MeasurableSpace E] (hC : 0 ≤ C) (needs : Bool)
    (T : ∀ i, H i × rowSample d (n i) → E)
    (F : (r : BlockPaper.Row.{0} d c (max C (C*C))) → r.Ω → E)
    (formula : (r : RegularLaw d c C) → (m : ℕ) → rowSample d m → E)
    (form : ∀ (r : RegularLaw d c C) {m : ℕ} (hm : 0 < m) w,
      F (iidRow r hC hm) w = formula r m w)
    (data : ∀ i h, h ∈ reg i → ∃ r : RegularLaw d c C,
      (P i).map (fun z => f i (h,z)) = r.law ∧ ∀ w, T i (h,w) = formula r (n i) w) :
    (learnedDesign n grow P μ f mf reg mreg regular).Represents needs (fun _ _ => 0) T F := by
  intro i h hh
  change h ∈ (if 0 < n i then reg i else ∅) at hh
  by_cases hn : 0 < n i
  · rw [if_pos hn] at hh
    obtain ⟨r,law,stat⟩ := data i h hh
    refine ⟨iidRow r hC hn,rfl,fun _ => (iidDrift r hC hn).le,?_⟩
    intro A _
    change (learnedRowsKernel (P i) (n i) (f i) h).real ((fun w => T i (h,w)) ⁻¹' A) =
      (sampleLaw (n i) r.law).real (F (iidRow r hC hn) ⁻¹' A)
    rw [learnedRowsKernel_apply _ (mf i) h,law]
    have eq : (fun w => T i (h,w)) = F (iidRow r hC hn) := by
      funext w
      rw [stat,form]
    rw [eq]
    rfl
  · rw [if_neg hn] at hh
    exact hh.elim

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem zeroBound {i : ι} (t p : ℝ) (ht : 0<t) (hp : 0<p) :
    (μ i).real {_h : H i | t ≤ (0:ℝ)} ≤ p := by
  simp [not_le.mpr ht,hp.le]

end
end GenericML.RevisedD1
