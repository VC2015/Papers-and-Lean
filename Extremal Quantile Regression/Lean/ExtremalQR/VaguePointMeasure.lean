import ExtremalQR.VagueLaw
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Measure.Dirac
open Filter Set MeasureTheory Topology TopologicalSpace
open scoped CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
/-- A locally finite point measure, with repeated atoms allowed. On each
compact set its restriction is a finite sum of unit point masses. -/
structure VaguePointMeasure (E : Type*) [TopologicalSpace E] [MeasurableSpace E] where
  measure : Measure E
  onCompact : ∀ K : Set E, IsCompact K → ∃ (n : ℕ) (x : Fin n → E),
    (∀ i, x i ∈ K) ∧ measure.restrict K = ∑ i, Measure.dirac (x i)

namespace VaguePointMeasure
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

def eval (μ : VaguePointMeasure E) (f : E →C_c ℝ) : ℝ := ∫ x, f x ∂μ.measure

instance : TopologicalSpace (VaguePointMeasure E) := TopologicalSpace.induced eval inferInstance
instance : MeasurableSpace (VaguePointMeasure E) := borel _
instance : BorelSpace (VaguePointMeasure E) := ⟨rfl⟩

theorem continuous_eval : Continuous (eval (E := E)) := continuous_induced_dom
theorem measurable_tests (s : Finset (E →C_c ℝ)) : Measurable (observe eval s) :=
  (continuous_pi fun i : s => (continuous_apply i.1).comp continuous_eval).measurable

/-- For a hereditarily Lindelöf vague space, convergence of joint compactly
supported test integrals suffices for weak convergence of the Borel laws. -/
theorem weak_of_integral_vectors [HereditarilyLindelofSpace (VaguePointMeasure E)]
    (P : ℕ → ProbabilityMeasure (VaguePointMeasure E)) (Q : ProbabilityMeasure (VaguePointMeasure E))
    (law : ∀ s : Finset (E →C_c ℝ), Tendsto (fun n => (P n).map (measurable_tests s).aemeasurable)
      atTop (𝓝 (Q.map (measurable_tests s).aemeasurable))) :
    Tendsto P atTop (𝓝 Q) :=
  law_of_finite_tests eval ⟨rfl⟩ P Q law

/-- On a fixed compact window the evaluations use the same atoms for all
test functions supported there. This also covers ties in empirical rows. -/
theorem eval_on_window [T2Space E] [BorelSpace E] (μ : VaguePointMeasure E) (K : Set E) (compact : IsCompact K) :
    ∃ (n : ℕ) (x : Fin n → E), (∀ i, x i ∈ K) ∧
      ∀ f : E →C_c ℝ, Function.support f ⊆ K → μ.eval f = ∑ i, f (x i) := by
  obtain ⟨n,x,mem,h⟩ := μ.onCompact K compact
  refine ⟨n,x,mem,?_⟩
  intro f supp
  change (∫ y, f y ∂μ.measure) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun y hy => not_ne_iff.mp (fun hn => hy (supp hn))),h]
  rw [integral_finset_sum_measure]
  · simp [integral_dirac]
  · exact fun i _ => integrable_dirac
end VaguePointMeasure
end
end ExtremalQR.PointProcess
