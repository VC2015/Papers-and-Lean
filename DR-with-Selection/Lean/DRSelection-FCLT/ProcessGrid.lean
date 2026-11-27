import FiniteGridBL
import BootstrapOuterSections
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A bounded real process is a bounded function on its index set, with the
supremum norm. We give the index set the discrete topology here so every
bounded path belongs to this space. The semimetric used for stochastic
equicontinuity can then be chosen independently. Vector-valued indices can
be combined with their finite coordinate indices. -/

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction Topology
noncomputable section
namespace DRSelection.Bootstrap

variable {T : Type*} [TopologicalSpace T] [DiscreteTopology T] {k : ℕ}

/-- Evaluate a bounded path at the selected index points. -/
noncomputable def readGrid (points : Fin k → T) (z : T →ᵇ ℝ) : Fin k → ℝ := fun i => z (points i)

/-- Assign each process index the value of its designated grid representative. -/
noncomputable def extendGrid (index : T → Fin k) (v : Fin k → ℝ) : T →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨v ∘ index, continuous_of_discreteTopology⟩ (2 * dist v 0)
    (by
      intro x y
      have hx := dist_le_pi_dist v 0 (index x)
      have hy := dist_le_pi_dist v 0 (index y)
      change dist (v (index x)) (v (index y)) ≤ 2 * dist v 0
      simp only [Pi.zero_apply] at hx hy
      linarith [dist_triangle_right (v (index x)) (v (index y)) 0])

omit [DiscreteTopology T] in
theorem readGrid_lipschitz (points : Fin k → T) : LipschitzWith 1 (readGrid points) := by
  apply LipschitzWith.mk_one
  intro z z'
  exact (dist_pi_le_iff dist_nonneg).2 fun i => BoundedContinuousFunction.dist_coe_le_dist (points i)

theorem extendGrid_lipschitz (index : T → Fin k) : LipschitzWith 1 (extendGrid index) := by
  apply LipschitzWith.mk_one
  intro v v'
  exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t => dist_le_pi_dist v v' (index t)

/-- A reconstruction error exceeds δ exactly when some index differs
from its own representative by more than δ. -/
theorem grid_error_exceeds_iff (points : Fin k → T) (index : T → Fin k) (z : T →ᵇ ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    δ < dist z (extendGrid index (readGrid points z)) ↔
      ∃ t, δ < |z t - z (points (index t))| := by
  rw [← not_le,BoundedContinuousFunction.dist_le hδ,not_forall]
  simp only [not_le,Real.dist_eq]
  rfl

/-- The conditional multiplier limit on all bounded paths follows from the
conditional limits on finite grids, outer control of oracle increments around
the grid representatives, and a negligible joint feasible-to-oracle error. -/
theorem feasible_bounded_process_limit
    [MeasurableSpace (T →ᵇ ℝ)] [BorelSpace (T →ᵇ ℝ)]
    {D V : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (V n)]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (L : Measure (T →ᵇ ℝ)) [IsProbabilityMeasure L]
    (X Y : (n : ℕ) → D n → V n → T →ᵇ ℝ)
    (hX : ∀ n d (h : BLTest (T →ᵇ ℝ)), AEStronglyMeasurable (fun v => h.test (X n d v)) (Q n))
    (hY : ∀ n d (h : BLTest (T →ᵇ ℝ)), AEStronglyMeasurable (fun v => h.test (Y n d v)) (Q n))
    (ks : ℕ → ℕ) (points : (m : ℕ) → Fin (ks m) → T) (index : (m : ℕ) → T → Fin (ks m))
    (finiteLimits : ∀ m, VanishesInOuterProbability P (fun n d =>
      lawGap (Q n) (readGrid (points m) ∘ Y n d) (L.map (readGrid (points m)))))
    (smallIncrements : ∀ δ > 0, ∀ κ > 0, ∀ η > 0, ∃ m,
      L.real {z | ∃ t, δ < |z t - z (points m (index m t))|} ≤ κ ∧
      ∀ᶠ n in atTop, ((P n).prod (Q n)).real {p | ∃ t,
        δ < |Y n p.1 p.2 t - Y n p.1 p.2 (points m (index m t))|} ≤ κ * η)
    (smallError : VanishesInOuterProbability (fun n => (P n).prod (Q n))
      (fun n p => dist (X n p.1 p.2) (Y n p.1 p.2))) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (X n d) L) := by
  apply conditional_law_transfer P Q L X Y hX hY _
    (conditional_vanishes_of_joint P Q _ smallError)
  apply conditional_law_from_finite_grids P Q L Y hY ks (fun m => readGrid (points m))
    (fun m => extendGrid (index m)) (fun m => readGrid_lipschitz (points m))
    (fun m => extendGrid_lipschitz (index m)) finiteLimits
  intro δ hδ κ hκ η hη
  obtain ⟨m,hL,hProd⟩ := smallIncrements δ hδ κ hκ η hη
  refine ⟨m,?_,?_⟩
  · simpa only [grid_error_exceeds_iff _ _ _ hδ.le] using hL
  filter_upwards [hProd] with n hn
  let B := {p : D n × V n | δ < dist (Y n p.1 p.2) (extendGrid (index m) (readGrid (points m) (Y n p.1 p.2)))}
  have hb : ((P n).prod (Q n)).real B ≤ κ * η := by
    simpa only [B,grid_error_exceeds_iff _ _ _ hδ.le] using hn
  exact (conditional_outer_tail_bound (P n) (Q n) B hκ).trans
    ((div_le_iff₀ hκ).2 (by linarith))

end DRSelection.Bootstrap
