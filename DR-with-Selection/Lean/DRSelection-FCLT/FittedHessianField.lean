import CellPopulation
import UniformArgmaxConsistency

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.ScoreIncrements DRSelection.FCLT.Brackets DRSelection.FCLT.BracketULLN
open DRSelection.GaussianDyadic DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d k m : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]
variable (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)

/-- The common sampling and selected-outcome conditions for each derivative
or log likelihood entry. -/
structure CellSample where
  ind : Pairwise fun i j => IndepFun (X i) (X j) μ
  same : ∀ i, IdentDistrib (X i) (X 0) μ μ
  law : IdentDistrib (X 0) id μ P
  hD : MeasurableSet D
  hY : Measurable Y
  M : ℝ
  hM : 0 ≤ M
  stripMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      P.real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l)

noncomputable def empiricalCell (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (p : ℕ × O) (t : Interval) (x : Fin d → ℝ) : ℝ :=
  average X (score D Y c t x) p.1 p.2

variable (data : CellSample μ P X D Y)

include data


/-- Evaluate the empirical Hessian, cross-Jacobian, or score at any uniformly
consistent random parameter curve estimated from the same observations. -/
theorem fitted_cell_converges (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (hc : CellRegular c)
    (θ : Interval → Fin d → ℝ) (hθ : ∀ t, InBox (θ t)) (fit : ℕ × O → Interval → Fin d → ℝ)
    (hfit : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, InBox (fit p t)) (con : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    TendstoUniformly (fun p t => empiricalCell X D Y c p t (fit p t))
      (fun t => population P D Y c t (θ t)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have gap : 0 < ε/(2*(hc.L+1)) := div_pos he (by linarith [hc.hL])
  filter_upwards [cell_outer_law μ P X data.ind data.same data.law D data.hD Y data.hY data.M data.hM
    data.stripMass c hc (ε/2) (half_pos he), hfit, Metric.tendstoUniformly_iff.mp con _ gap] with p hp hb hh t
  have u := hp (fit p t) (hb t) t t.prop
  have b := population_param P D data.hD Y data.hY c hc t (θ t) (fit p t) (hθ t) (hb t)
  apply (dist_triangle _ (population P D Y c t (fit p t)) _).trans_lt
  have eq : dist (population P D Y c t (fit p t)) (empiricalCell X D Y c p t (fit p t)) < ε/2 := by
    rw [dist_comm]
    exact u
  have hs := (lt_div_iff₀ (by linarith [hc.hL] : 0 < 2*(hc.L+1))).mp (hh t)
  linarith [dist_nonneg (x := θ t) (y := fit p t)]

local instance {j l : ℕ} : MetricSpace (Matrix (Fin j) (Fin l) ℝ) :=
  inferInstanceAs (MetricSpace (Fin j → Fin l → ℝ))

theorem fitted_matrix_converges
    (c : Fin k → Fin m → Fin 3 → (Fin d → ℝ) → Z → ℝ) (hc : ∀ i j, CellRegular (c i j))
    (θ : Interval → Fin d → ℝ) (hθ : ∀ t, InBox (θ t)) (fit : ℕ × O → Interval → Fin d → ℝ)
    (hfit : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, InBox (fit p t)) (con : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    TendstoUniformly (fun p t => (fun i j => empiricalCell X D Y (c i j) p t (fit p t) : Matrix (Fin k) (Fin m) ℝ))
      (fun t i j => population P D Y (c i j) t (θ t)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have coords (i : Fin k) (j : Fin m) := Metric.tendstoUniformly_iff.mp
    (fitted_cell_converges μ P X D Y data (c i j) (hc i j) θ hθ fit hfit con) ε he
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (coords i))] with p hp t
  exact (dist_pi_lt_iff he).mpr (fun i => (dist_pi_lt_iff he).mpr (fun j => hp i j t))

/-- Compactness of the threshold set and pointwise nonsingularity of the
population Hessian suffice for uniform inversion of the full empirical field. -/
theorem fitted_hessian_inverse
    (c : Fin k → Fin k → Fin 3 → (Fin d → ℝ) → Z → ℝ) (hc : ∀ i j, CellRegular (c i j))
    (θ : Interval → Fin d → ℝ) (hθ : ∀ t, InBox (θ t)) (cont : Continuous θ)
    (fit : ℕ × O → Interval → Fin d → ℝ)
    (hfit : ∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, InBox (fit p t)) (con : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (nonsing : ∀ t, Matrix.det (fun i j => population P D Y (c i j) t (θ t)) ≠ 0) :
    let H : Interval → Matrix (Fin k) (Fin k) ℝ := fun t i j => population P D Y (c i j) t (θ t)
    let Hhat : (ℕ × O) → Interval → Matrix (Fin k) (Fin k) ℝ := fun p t i j => empiricalCell X D Y (c i j) p t (fit p t)
    (∀ᶠ p in (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)), ∀ t, (Hhat p t).det ≠ 0) ∧
      TendstoUniformly (fun p t => (Hhat p t)⁻¹) (fun t => (H t)⁻¹) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
  apply uniform_matrix_inverse _ _ nonsing _ (fitted_matrix_converges μ P X D Y data c hc θ hθ fit hfit con)
  apply continuous_matrix
  intro i j
  exact (population_continuousOn P D data.hD Y data.hY data.M data.hM data.stripMass (c i j) (hc i j)).comp_continuous
    (continuous_id.prodMk cont) (fun t => ⟨mem_univ _,hθ t⟩)

end DRSelection.Fit
