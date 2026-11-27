import HessianFit
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Set Metric
open scoped Topology Uniformity
noncomputable section
namespace DRSelection.Fit
variable {A I X Y : Type*} [TopologicalSpace I] [CompactSpace I]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {l : Filter A}

/-- Uniform convergence into a compact population range permits a common
continuity neighborhood even when the fitted functions are discontinuous. -/
theorem uniform_compact_range_map (f : I → X) (hf : Continuous f)
    (F : A → I → X) (hF : TendstoUniformly F f l) (g : X → Y)
    (hg : ∀ i, ContinuousAt g (f i)) :
    TendstoUniformly (fun a i => g (F a i)) (fun i => g (f i)) l := by
  intro U hU
  have h := (isCompact_range hf).uniformContinuousAt_of_continuousAt g
    (fun _ ⟨i,he⟩ => he ▸ hg i) hU
  filter_upwards [hF _ h] with p hp i
  exact hp i (mem_range_self i)

theorem uniform_range_eventually_open (f : I → X) (hf : Continuous f)
    (F : A → I → X) (hF : TendstoUniformly F f l) (U : Set X)
    (hU : IsOpen U) (hin : ∀ i, f i ∈ U) :
    ∀ᶠ p in l, ∀ i, F p i ∈ U := by
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_range hf).exists_thickening_subset_open hU (range_subset_iff.mpr hin)
  filter_upwards [Metric.tendstoUniformly_iff.mp hF δ hδ] with p hp i
  exact hsub (mem_thickening_iff.mpr ⟨f i,mem_range_self i, (dist_comm _ _).trans_lt (hp i)⟩)

/-- Uniform consistency of the Hessian field and pointwise nonsingularity of
its continuous limit give simultaneous invertibility with probability tending
to one and uniform convergence of its inverses. -/
theorem uniform_inverse {R : Type*} [NormedRing R] [CompleteSpace R] [HasSummableGeomSeries R]
    (H : I → R) (hH : Continuous H) (unit : ∀ i, IsUnit (H i))
    (fit : A → I → R) (hf : TendstoUniformly fit H l) :
    (∀ᶠ a in l, ∀ i, IsUnit (fit a i)) ∧
    TendstoUniformly (fun a i => Ring.inverse (fit a i)) (fun i => Ring.inverse (H i)) l := by
  refine ⟨uniform_range_eventually_open H hH fit hf _ Units.isOpen unit,?_⟩
  apply uniform_compact_range_map H hH fit hf
  intro i
  rw [← (unit i).unit_spec]
  exact NormedRing.inverse_continuousAt _

local instance {k m : ℕ} : MetricSpace (Matrix (Fin k) (Fin m) ℝ) :=
  inferInstanceAs (MetricSpace (Fin k → Fin m → ℝ))

/-- In matrix coordinates the criterion for uniform inversion requires only
a nonzero determinant at each population threshold. -/
theorem uniform_matrix_inverse {k : ℕ} (H : I → Matrix (Fin k) (Fin k) ℝ) (hH : Continuous H)
    (hn : ∀ i, (H i).det ≠ 0) (fit : A → I → Matrix (Fin k) (Fin k) ℝ)
    (hf : TendstoUniformly fit H l) :
    (∀ᶠ a in l, ∀ i, (fit a i).det ≠ 0) ∧
    TendstoUniformly (fun a i => (fit a i)⁻¹) (fun i => (H i)⁻¹) l := by
  refine ⟨uniform_range_eventually_open H hH fit hf {M | M.det ≠ 0}
    (isOpen_ne_fun continuous_id.matrix_det continuous_const) hn,?_⟩
  apply uniform_compact_range_map H hH fit hf
  intro i
  apply continuousAt_matrix_inv
  convert (continuousAt_inv₀ (hn i)) using 1
  exact funext Ring.inverse_eq_inv

/-- Once the consistently estimated constrained maximizers are in the
interior, their unrestricted score equations hold at every threshold. -/
theorem uniform_maximizer_foc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (θ : I → E) (hθ : Continuous θ) (hInt : ∀ i, θ i ∈ interior K)
    (fit : A → I → E) (hf : TendstoUniformly fit θ l) (Q : A → I → E → ℝ)
    (opt : ∀ᶠ a in l, ∀ i, IsMaxOn (Q a i) K (fit a i)) :
    ∀ᶠ a in l, ∀ i, fit a i ∈ interior K ∧ fderiv ℝ (Q a i) (fit a i) = 0 := by
  filter_upwards [uniform_range_eventually_open θ hθ fit hf _ isOpen_interior hInt,opt] with a ha hm i
  exact ⟨ha i,((hm i).isLocalMax (mem_interior_iff_mem_nhds.mp (ha i))).fderiv_eq_zero⟩

end DRSelection.Fit
