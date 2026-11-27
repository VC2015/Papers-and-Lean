import CellCoordinate
import SegmentJacobian
import UniformScoreConsistency

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.StochasticZ DRSelection.Fit
open scoped Topology
noncomputable section
namespace DRSelection.TwoStep

variable {Z W Ω : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω] {r d : ℕ}

/-- For a compact parameter set and an identified population score, the
uniform consistency needed in the expansion follows from the sample score
equations and the cell law of large numbers. -/
theorem uniform_cell_root (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)
    (c : Fin d → Fin 3 → (Fin r → ℝ) → Z → ℝ) (hc : ∀ i, CellRegular (c i))
    (K : Set (Fin r → ℝ)) (hK : IsCompact K) (box : ∀ x ∈ K, InBox x)
    (θ : Interval → Fin r → ℝ) (inside : ∀ t, θ t ∈ K)
    (center : ∀ t i, population P D Y (c i) t (θ t) = 0)
    (unique : ∀ t x, x ∈ K → (∀ i, population P D Y (c i) t x = 0) → x = θ t)
    (fit : ℕ × Ω → Interval → Fin r → ℝ)
    (admit : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), ∀ t, fit p t ∈ K)
    (root : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      ∀ t i, empiricalCell X D Y (c i) p t (fit p t) = 0) :
    TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
  apply uniform_consistency_of_score atTop (fun _ : ℕ => μ.toOuterMeasure) K hK
    (fun v i => population P D Y (c i) v.1 v.2) _ θ
    (fun t => ⟨inside t,funext (center t)⟩)
    (fun t x hx h => unique t x hx (fun i => congrFun h i))
    (fun p t x i => empiricalCell X D Y (c i) p t x) fit admit
  · intro δ hδ
    have each (i : Fin d) := cell_outer_law μ P X data.ind data.same data.law D data.hD Y data.hY data.M data.hM
      data.stripMass (c i) (hc i) δ hδ
    filter_upwards [Filter.eventually_all.mpr each] with p hp t x hx
    exact (dist_pi_lt_iff hδ).mpr fun i => hp i x (box _ hx) t t.prop
  · intro δ hδ
    filter_upwards [root] with p hp t
    have eq : (fun i => empiricalCell X D Y (c i) p t (fit p t)) = 0 := funext (hp t)
    rw [eq,norm_zero]
    exact hδ
  · apply continuousOn_pi.mpr
    intro i
    exact (population_continuousOn P D data.hD Y data.hY data.M data.hM data.stripMass (c i) (hc i)).mono
      (fun _ h => ⟨h.1,box _ h.2⟩)

end DRSelection.TwoStep
