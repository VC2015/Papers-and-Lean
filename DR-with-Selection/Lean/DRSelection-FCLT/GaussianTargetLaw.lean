import DyadicReconstruction
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Tight

/-! Evaluating a continuous path on a fixed countable dense subset
determines it uniquely. This gives a measurable embedding into a countable
product and allows the path reconstructed from the Gaussian grid values to
be treated as a random element of the space of continuous functions. -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology NNReal

noncomputable section
namespace DRSelection.GaussianDyadic

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def gridNode (m j : ℕ) (hj : j ≤ 32^m) : Interval :=
  ⟨grid m j,div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩

/-- A node stays fixed under all subsequent grid refinements. -/
theorem staircase_gridNode (z : ℝ → ℝ) (m j : ℕ) (hj : j ≤ 32^m) (r : ℕ) :
    staircase z (m+r) (gridNode m j hj) = z (grid m j) := by
  have idx : index (m+r) (gridNode m j hj) = j*32^r := by
    change ⌊(32:ℝ)^(m+r)*((j:ℝ)/(32:ℝ)^m)⌋₊ = _
    rw [pow_add, show (32:ℝ)^m*(32:ℝ)^r*((j:ℝ)/32^m) = (j*32^r : ℕ) by
      push_cast
      field_simp
      ring]
    exact Nat.floor_natCast _
  unfold staircase
  rw [idx]
  congr 1
  dsimp [grid]
  push_cast
  rw [pow_add]
  field_simp
  ring

private noncomputable def gaussianTargetLawLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] gaussianTargetLawLocalInstance0
private noncomputable def gaussianTargetLawLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] gaussianTargetLawLocalInstance1

private theorem measurable_from_coordinates {Q : Measure Ω} {F : Ω → C(Interval,ℝ)}
    (coords : ∀ t, AEMeasurable (fun ω => F ω t) Q) : AEMeasurable F Q := by
  let e := fun (f : C(Interval,ℝ)) (n : ℕ) => f (denseSeq Interval n)
  have inj : Function.Injective e := by
    intro f g eqn
    exact DFunLike.coe_injective ((denseRange_denseSeq Interval).equalizer f.continuous g.continuous eqn)
  have cont : Continuous e := continuous_pi (fun n => continuous_eval_const _)
  exact (cont.measurableEmbedding inj).aemeasurable_comp_iff.mp
    (aemeasurable_pi_lambda _ (fun n => coords (denseSeq Interval n)))

/-- A centered Gaussian grid family whose adjacent increment variances are
at most C times the mesh width induces a tight probability law on continuous
paths. The random path agrees with the original observations at every grid
node simultaneously almost surely. Values supplied outside the grid are unused. -/
theorem continuous_grid_law (Q : Measure Ω) [IsProbabilityMeasure Q] (Z : ℝ → Ω → ℝ)
    (C : ℝ) (variance : (m : ℕ) → Fin (32^m) → ℝ≥0)
    (meas : ∀ m j, j ≤ 32^m → Measurable (Z (grid m j)))
    (normal : ∀ m (j : Fin (32^m)), Q.map (increment Z m j) = gaussianReal 0 (variance m j))
    (rate : ∀ m j, (variance m j : ℝ) ≤ C*(1/32:ℝ)^m) :
    ∃ F : Ω → C(Interval,ℝ), AEMeasurable F Q ∧ IsProbabilityMeasure (Q.map F) ∧
      IsTightMeasureSet {Q.map F} ∧
      (∀ᵐ ω ∂Q, ∀ m j (hj : j ≤ 32^m), F ω (gridNode m j hj) = Z (grid m j) ω) ∧
      (∀ᵐ ω ∂Q, ∀ t, Tendsto (fun m => staircase (fun s => Z s ω) m t) atTop (𝓝 (F ω t))) := by
  classical
  let good := fun ω => ∃ M : ℕ, ∀ m ≥ M, ∀ j : Fin (32^m), |increment Z m j ω| ≤ (1/2:ℝ)^m
  have measInc (m : ℕ) (j : Fin (32^m)) : Measurable (increment Z m j) :=
    (meas m _ j.isLt).sub (meas m _ j.isLt.le)
  have good_ae : ∀ᵐ ω ∂Q, good ω := by
    filter_upwards [ae_adjacent_bound Q Z C variance measInc normal rate] with ω h
    exact eventually_atTop.mp h
  have build (ω : Ω) (h : good ω) : ∃ f : C(Interval,ℝ), ∀ t,
      Tendsto (fun m => staircase (fun s => Z s ω) m t) atTop (𝓝 (f t)) := by
    obtain ⟨M,hM⟩ := h
    obtain ⟨f,hf⟩ := reconstruct (fun s => Z s ω) M hM
    refine ⟨f,fun t => (tendsto_add_atTop_iff_nat M).mp ?_⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) (fun n => by simpa [Nat.add_comm n M] using hf n t)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 64
  let F : Ω → C(Interval,ℝ) := fun ω => if h : good ω then (build ω h).choose else 0
  have agree : ∀ᵐ ω ∂Q, ∀ t, Tendsto (fun m => staircase (fun s => Z s ω) m t) atTop (𝓝 (F ω t)) := by
    filter_upwards [good_ae] with ω h
    simpa [F,dif_pos h] using (build ω h).choose_spec
  have measurableF : AEMeasurable F Q := by
    apply measurable_from_coordinates
    intro t
    exact aemeasurable_of_tendsto_metrizable_ae atTop
      (fun m => (meas m (index m t) (index_le m t)).aemeasurable) (agree.mono (fun ω h => h t))
  have prob : IsProbabilityMeasure (Q.map F) := isProbabilityMeasure_map measurableF
  refine ⟨F,measurableF,prob,isTightMeasureSet_singleton,?_,agree⟩
  filter_upwards [agree] with ω h
  intro m j hj
  have hh := (tendsto_add_atTop_iff_nat m).mpr (h (gridNode m j hj))
  simp_rw [Nat.add_comm _ m,staircase_gridNode] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

end DRSelection.GaussianDyadic
