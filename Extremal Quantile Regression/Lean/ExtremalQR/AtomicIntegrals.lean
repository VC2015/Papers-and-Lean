import ExtremalQR.AtomicPointMeasure
open Filter Set MeasureTheory Topology TopologicalSpace
open scoped Topology ENNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {E ι : Type*} [Countable ι] [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]

instance (μ : VaguePointMeasure E) : IsFiniteMeasureOnCompacts μ.measure where
  lt_top_of_isCompact K hc := by
    obtain ⟨n,z,_,h⟩ := μ.onCompact K hc
    have h' := congrArg (fun m : Measure E => m univ) h
    simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.finset_sum_apply,
      measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one] at h'
    rw [h']
    exact ENNReal.natCast_lt_top _

theorem pointOfAtoms_eval (a : Set ι) (z : ι → E) (lf) (f : E →C_c ℝ) :
    (pointOfAtoms a z lf).eval f = ∑' i, a.indicator (fun j => f (z j)) i := by
  classical
  have integr := f.continuous.integrable_of_hasCompactSupport (μ := (pointOfAtoms a z lf).measure) f.hasCompactSupport
  refine (integral_sum_measure (μ := fun i => a.indicator (fun j => Measure.dirac (z j)) i) integr).trans ?_
  apply tsum_congr
  intro i
  by_cases mem : i ∈ a <;> simp [mem]

theorem pointOfAtoms_simple (a : Set ι) (z : ι → E) (lf) (inj : InjOn z a) : (pointOfAtoms a z lf).Simple := by
  classical
  apply simple_of_singletons
  intro x
  have fin := lf {x} (isCompact_singleton (x := x))
  rw [pointOfAtoms_count a z lf {x} (measurableSet_singleton x) fin]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have h := fin.mem_toFinset.mp hi
  have k := fin.mem_toFinset.mp hj
  exact inj h.1 k.1 ((mem_singleton_iff.mp h.2).trans (mem_singleton_iff.mp k.2).symm)
end
end ExtremalQR.PointProcess
