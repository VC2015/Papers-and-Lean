import ExtremalQR.RegressionPointWeak
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {E F : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace F] [T2Space F] [MeasurableSpace F] [BorelSpace F]

/-- Transfer a point measure through a homeomorphism of the state space. -/
def transportPoints (e : E ≃ₜ F) (p : VaguePointMeasure E) : VaguePointMeasure F where
  measure := p.measure.map e
  onCompact K hc := by
    obtain ⟨n,z,ins,h⟩ := p.onCompact (e ⁻¹' K) (e.isCompact_preimage.mpr hc)
    refine ⟨n,fun i => e (z i),ins,?_⟩
    rw [Measure.restrict_map e.continuous.measurable hc.measurableSet,h]
    ext U mu
    rw [Measure.map_apply e.continuous.measurable mu,Measure.finset_sum_apply,Measure.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases mem : e (z i) ∈ U <;> simp [Measure.dirac_apply' _ mu,Measure.dirac_apply' _ (e.continuous.measurable mu),mem]

def pullPointTest (e : E ≃ₜ F) (f : F →C_c ℝ) : E →C_c ℝ where
  toFun := fun x => f (e x)
  continuous_toFun := f.continuous.comp e.continuous
  hasCompactSupport' := by
    change IsCompact (closure (e ⁻¹' Function.support f))
    rw [← e.preimage_closure]
    exact e.isCompact_preimage.mpr f.hasCompactSupport

theorem transportPoints_eval (e : E ≃ₜ F) (p : VaguePointMeasure E) (f : F →C_c ℝ) :
    (transportPoints e p).eval f = p.eval (pullPointTest e f) :=
  integral_map e.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable

theorem continuous_transportPoints (e : E ≃ₜ F) : Continuous (transportPoints e) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  simpa only [Function.comp_apply,transportPoints_eval] using
    (continuous_apply (pullPointTest e f)).comp (VaguePointMeasure.continuous_eval (E := E))

theorem transport_weak_points {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (R : ProbabilityMeasure Ω') {X : ℕ → Ω → VaguePointMeasure E}
    {Y : Ω' → VaguePointMeasure E} (law : Extreme.WeakLimit P R X Y) (e : E ≃ₜ F) :
    Extreme.WeakLimit P R (fun n => transportPoints e ∘ X n) (transportPoints e ∘ Y) := by
  obtain ⟨mx,my,lim⟩ := law
  let c := continuous_transportPoints e
  let m := c.measurable
  refine ⟨fun n => m.comp_aemeasurable (mx n),m.comp_aemeasurable my,?_⟩
  have b : R.map (m.comp_aemeasurable my) = (R.map my).map m.aemeasurable :=
    Subtype.ext (AEMeasurable.map_map_of_aemeasurable m.aemeasurable my).symm
  have a (n) : P.map (m.comp_aemeasurable (mx n)) = (P.map (mx n)).map m.aemeasurable :=
    Subtype.ext (AEMeasurable.map_map_of_aemeasurable m.aemeasurable (mx n)).symm
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim c
  exact b.symm ▸ h.congr (fun n => (a n).symm)
end
end ExtremalQR.PointProcess
