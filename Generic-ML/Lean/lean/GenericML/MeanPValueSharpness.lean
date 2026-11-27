import GenericML.SplitQuantiles
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.MeasureTheory.Group.Measure

/-! Two exactly uniform p-values whose arithmetic mean saturates the
factor-two bound. Reflection of the lower part of the unit interval leaves
each marginal uniform and puts an atom at the rejection cutoff in the mean. -/
open MeasureTheory Set
namespace GenericML.MeanPValueSharpness
noncomputable section

def uniform01 : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform01 where
  measure_univ := by simp [uniform01,Real.volume_Icc]

def reflected (u x : ℝ) : ℝ := if x ∈ Icc 0 (2*u) then 2*u-x else x

theorem measurable_reflected (u : ℝ) : Measurable (reflected u) :=
  Measurable.ite measurableSet_Icc (measurable_const.sub measurable_id) measurable_id

/-- The reflection preserves the uniform measure on [0,1] because it
preserves Lebesgue measure on [0,2u] and is the identity elsewhere. -/
theorem reflected_uniform {u : ℝ} (high : 2*u≤1) :
    MeasurePreserving (reflected u) uniform01 uniform01 := by
  let s := Icc 0 (2*u)
  have sm : MeasurableSet s := measurableSet_Icc
  have restrict_low : uniform01.restrict s = volume.restrict s :=
    Measure.restrict_restrict_of_subset (Icc_subset_Icc le_rfl high)
  have on_low : (uniform01.restrict s).map (reflected u) = uniform01.restrict s := by
    rw [restrict_low]
    have h := Measure.map_congr (mβ:=inferInstance) (μ:=volume.restrict s) (f:=reflected u) (g:=fun x => 2*u-x) (by
      filter_upwards [ae_restrict_mem sm] with x hx
      exact if_pos hx)
    rw [h]
    have inv : (fun x : ℝ => 2*u-x) ⁻¹' s = s := by
      simp [s,Set.preimage_const_sub_Icc]
    have r := Measure.restrict_map (μ:=volume) (f:=fun x : ℝ => 2*u-x)
      (measurable_const.sub measurable_id) sm
    rw [inv,Measure.map_sub_left_eq_self] at r
    exact r.symm
  have off_low : (uniform01.restrict sᶜ).map (reflected u) = uniform01.restrict sᶜ := by
    have h := Measure.map_congr (mβ:=inferInstance) (μ:=uniform01.restrict sᶜ) (f:=reflected u) (g:=id) (by
      filter_upwards [ae_restrict_mem sm.compl] with x hx
      exact if_neg hx)
    rw [h,Measure.map_id]
  refine ⟨measurable_reflected u,?_⟩
  have decomp := Measure.restrict_add_restrict_compl (μ:=uniform01) sm
  calc
    _ = (uniform01.restrict s + uniform01.restrict sᶜ).map (reflected u) :=
      congrArg (fun μ : Measure ℝ => μ.map (reflected u)) decomp.symm
    _ = uniform01 := by rw [Measure.map_add _ _ (measurable_reflected u), on_low,off_low,decomp]

/-- The exact marginal rejection probability of an untransformed uniform
p-value at every cutoff in the unit interval. -/
theorem uniform_lowerTail {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    uniform01.real (Iic t) = t := by
  rw [uniform01,measureReal_restrict_apply measurableSet_Iic]
  have identity : Iic t ∩ Icc 0 1 = Icc 0 t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht'⟩⟩
  rw [identity,Real.volume_real_Icc_of_le ht,sub_zero]

def pair (u x : ℝ) : Fin 2 → ℝ := ![x,reflected u x]

theorem pairMean (u x : ℝ) :
    FiniteSplits.average (pair u x) = (x+reflected u x)/2 := by
  simp [FiniteSplits.average,pair,Fin.sum_univ_two]

theorem uniform_marginals {u : ℝ} (high : 2*u≤1) (i : Fin 2) :
    MeasurePreserving (fun x => pair u x i) uniform01 uniform01 := by
  fin_cases i
  · exact MeasurePreserving.id _
  · exact reflected_uniform high

/-- Either p-value has exact rejection probability t at all nominal levels
between zero and one. -/
theorem marginalLowerTail {u t : ℝ} (high : 2*u≤1) (i : Fin 2) (ht : 0≤t) (ht' : t≤1) :
    uniform01.real {x | pair u x i≤t} = t := by
  have m := uniform_marginals high i
  change uniform01.real ((fun x => pair u x i) ⁻¹' Iic t) = t
  rw [← map_measureReal_apply m.measurable measurableSet_Iic, m.map_eq, uniform_lowerTail ht ht']

private theorem cutoff_event {u : ℝ} (hu : 0≤u) :
    {x | FiniteSplits.average (pair u x) ≤ u} = Iic (2*u) := by
  ext x
  rw [Set.mem_setOf_eq,pairMean,Set.mem_Iic]
  by_cases low : x ∈ Icc 0 (2*u)
  · rw [reflected,if_pos low]
    exact iff_of_true (by linarith) low.2
  · rw [reflected,if_neg low]
    constructor
    · intro h; linarith
    · intro h
      have neg : x < 0 := lt_of_not_ge (fun z => low ⟨z,h⟩)
      linarith

/-- For two continuously uniform marginal p-values, their arithmetic mean
rejects with probability exactly 2u at the inclusive cutoff u≤1/2. -/
theorem exactDoubleSize {u : ℝ} (hu : 0≤u) (high : 2*u≤1) :
    (∀ i : Fin 2, MeasurePreserving (fun x => pair u x i) uniform01 uniform01) ∧
      uniform01.real {x | FiniteSplits.average (pair u x) ≤ u} = 2*u := by
  refine ⟨uniform_marginals high,?_⟩
  rw [cutoff_event hu,uniform_lowerTail (by linarith) high]

/-- For strict rejection, set the reflected mean v strictly below u.
If u≤2v, the strict rejection probability at u is exactly 2v. -/
theorem strictCutoffSize {u v : ℝ} (hv : 0≤v) (below : v<u) (near : u≤2*v) (high : 2*v≤1) :
    (∀ i : Fin 2, MeasurePreserving (fun x => pair v x i) uniform01 uniform01) ∧
      uniform01.real {x | FiniteSplits.average (pair v x) < u} = 2*v := by
  refine ⟨uniform_marginals high,?_⟩
  have event : {x | FiniteSplits.average (pair v x)<u} = Iic (2*v) := by
    ext x
    rw [Set.mem_setOf_eq,pairMean,Set.mem_Iic]
    by_cases low : x ∈ Icc 0 (2*v)
    · rw [reflected,if_pos low]
      exact iff_of_true (by linarith) low.2
    · rw [reflected,if_neg low]
      constructor
      · intro h; linarith
      · intro h
        have neg : x < 0 := lt_of_not_ge (fun z => low ⟨z,h⟩)
        linarith
  rw [event,uniform_lowerTail (mul_nonneg (by norm_num) hv) high]

/-- No smaller constant can bound the strict rejection probability over all
dependence structures, even with exactly uniform marginal p-values. -/
theorem strictFactorSharp {c u : ℝ} (hc : 0≤c) (hc' : c<2) (hu : 0<u) (high : 2*u≤1) :
    ∃ p : ℝ → Fin 2 → ℝ,
      (∀ i, MeasurePreserving (fun x => p x i) uniform01 uniform01) ∧
      c*u < uniform01.real {x | FiniteSplits.average (p x)<u} := by
  let v := (2+c)*u/4
  have below : v<u := by dsimp [v]; nlinarith [mul_pos (sub_pos.mpr hc') hu]
  have near : u≤2*v := by dsimp [v]; nlinarith [mul_nonneg hc hu.le]
  obtain ⟨m,eq⟩ := strictCutoffSize (u:=u) (v:=v) (by dsimp [v]; positivity)
    below near (by linarith)
  refine ⟨pair v,m,?_⟩
  rw [eq]
  dsimp [v]
  nlinarith [mul_pos (sub_pos.mpr hc') hu]

end
end GenericML.MeanPValueSharpness
