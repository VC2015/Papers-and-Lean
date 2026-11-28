import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-! Part 3 of the proof of Theorem 4.1 subtracts a deterministic
vector that converges with sample size. The same argument applies to a
finite vector of quantiles. We bound the effect of changing a centering
vector directly on probability laws, in the Lévy–Prokhorov metric. -/

namespace ExtremalQR.Centering

open MeasureTheory Filter Metric TopologicalSpace
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The law after subtracting a deterministic vector. -/
def center (μ : ProbabilityMeasure E) (c : E) : ProbabilityMeasure E :=
  μ.map ((continuous_id.sub continuous_const : Continuous (fun x : E => x - c)).measurable.aemeasurable)

/-- Moving the centering vector by distance `r` moves its probability
law by at most `r` in Lévy–Prokhorov distance. -/
theorem center_distance (μ : ProbabilityMeasure E) (a b : E) :
    levyProkhorovDist (center μ a).toMeasure (center μ b).toMeasure ≤ dist a b := by
  apply levyProkhorovDist_le_of_forall_le _ _ dist_nonneg
  intro ε B hε hB
  unfold center
  rw [ProbabilityMeasure.map_apply' _ _ hB,
    ProbabilityMeasure.map_apply' _ _ isOpen_thickening.measurableSet]
  apply le_add_right
  apply measure_mono
  intro x hx
  change x - b ∈ thickening ε B
  apply mem_thickening_iff.mpr
  refine ⟨x-a, hx, ?_⟩
  have heq : (x-b) - (x-a) = a-b := by abel
  rw [dist_eq_norm, heq, ← dist_eq_norm]
  exact hε

/-- In (4.10) the uncentered limit law and the deterministic population
centering limit imply weak convergence to the centered law. The parameter
space can be the product for any finite collection of quantile orders. -/
theorem tendsto_center [SeparableSpace E] {I : Type*} {l : Filter I}
    {μ : I → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    {c : I → E} {η : E} (hμ : Tendsto μ l (𝓝 ν)) (hc : Tendsto c l (𝓝 η)) :
    Tendsto (fun i => center (μ i) (c i)) l (𝓝 (center ν η)) := by
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := E)
  have hfixed : Tendsto (fun i => center (μ i) η) l (𝓝 (center ν η)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν hμ (continuous_id.sub continuous_const)
  have hmetr : Tendsto (fun i => e (center (μ i) η)) l (𝓝 (e (center ν η))) :=
    e.continuous.continuousAt.tendsto.comp hfixed
  have hvary : Tendsto (fun i => e (center (μ i) (c i))) l (𝓝 (e (center ν η))) := by
    apply hmetr.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) (fun i => center_distance (μ i) η (c i))
    simpa using (tendsto_const_nhds (f := l) (x := η)).dist hc
  exact e.symm.continuous.continuousAt.tendsto.comp hvary

end

end ExtremalQR.Centering
