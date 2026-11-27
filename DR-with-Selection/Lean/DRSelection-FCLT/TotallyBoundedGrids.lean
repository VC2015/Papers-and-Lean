import CoupledPathTarget
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! The topology used for bounded sample paths can be discrete even when
the index class carries a different semimetric for Gaussian continuity.
Total boundedness in that semimetric gives finite nets simultaneously
suitable for every uniformly continuous path. -/
open Set Filter MeasureTheory
open DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

private theorem finite_net {I : Type*} [PseudoMetricSpace I] (tb : TotallyBounded (univ : Set I)) {r : ℝ} (hr : 0<r) :
    ∃ (n : ℕ) (points : Fin n → I) (anchor : I → Fin n), ∀ x, dist x (points (anchor x)) < r := by
  classical
  obtain ⟨U,hU,cover⟩ := Metric.totallyBounded_iff.mp tb r hr
  letI := hU.fintype
  have hit (x : I) : ∃ y : U, dist x y.val < r := by
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨y,hy⟩,hxy⟩
  let e := Fintype.equivFin U
  refine ⟨Fintype.card U,fun j => (e.symm j).val,fun x => e (hit x).choose,?_⟩
  intro x
  simpa using (hit x).choose_spec

/-- Construct a support's grids using the intrinsic, totally bounded
pseudometric of its class. The approximation property follows from
uniform continuity of each limiting path and requires no common Lipschitz
constant across the support. -/
theorem grid_support_of_totally_bounded {A I E : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [PseudoMetricSpace I] [TopologicalSpace E] (idIndex : A ≃ I) (tb : TotallyBounded (univ : Set I))
    (view : E → (A →ᵇ ℝ)) (cv : Continuous view) (iv : Function.Injective view)
    (uc : ∀ e, UniformContinuous (fun t : I => view e (idIndex.symm t))) :
    ∃ s : GridSupport A E, s.view = view := by
  classical
  let radius (m : ℕ) := (1/2:ℝ)^m
  have pos (m : ℕ) : 0 < radius m := pow_pos (by norm_num) _
  choose size pts ix close using fun m => finite_net tb (pos m)
  let points := fun m (j : Fin (size m)) => idIndex.symm (pts m j)
  let anchor := fun m (t : A) => ix m (idIndex t)
  have small : Tendsto radius atTop (𝓝 (0:ℝ)) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨⟨size,points,anchor,view,cv,iv,?_⟩,rfl⟩
  intro e
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := Metric.uniformContinuous_iff.mp (uc e) (ε/2) (half_pos hε)
  filter_upwards [small.eventually_lt_const hδ] with m hm
  apply lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 ?_) (half_lt_self hε)
  intro t
  have hg : dist (pts m (ix m (idIndex t))) (idIndex t) < δ := by
    rw [dist_comm]
    exact (close m _).trans hm
  simpa only [Equiv.symm_apply_apply] using (near hg).le

end DRSelection.TwoClass
