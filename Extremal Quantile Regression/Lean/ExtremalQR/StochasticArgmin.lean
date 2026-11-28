import ExtremalQR.Intermediate
import ExtremalQR.Centering

/-! # From the quadratic criterion to the law of the estimator

The score moves the minimizer of the limiting quadratic. Uniform approximation of
the drift on fixed balls and tightness of this moving minimizer imply asymptotic
equivalence of the two minimizers, on their original probability space.
-/
open Filter Set MeasureTheory ProbabilityTheory Metric TopologicalSpace
open scoped Topology ENNReal
namespace ExtremalQR.StochasticArgmin

/-- A small discrepancy between two random vectors in probability transfers weak convergence
of their laws. Both vectors can be computed from the same sample. -/
theorem weak_of_close {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    (P : ProbabilityMeasure Ω) (x z : ℕ → Ω → E)
    (mx : ∀ n, Measurable (x n)) (mz : ∀ n, Measurable (z n))
    (ν : ProbabilityMeasure E) (hz : Tendsto (fun n => P.map (mz n).aemeasurable) atTop (𝓝 ν))
    (close : ∀ r > 0, Tendsto (fun n => (P : Measure Ω) {w | r ≤ dist (x n w) (z n w)})
      atTop (𝓝 0)) :
    Tendsto (fun n => P.map (mx n).aemeasurable) atTop (𝓝 ν) := by
  let e := homeomorph_probabilityMeasure_levyProkhorov (Ω := E)
  have hz' := e.continuous.continuousAt.tendsto.comp hz
  apply e.symm.continuous.continuousAt.tendsto.comp
  change Tendsto (fun n => e (P.map (mx n).aemeasurable)) atTop (𝓝 (e ν))
  apply hz'.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  filter_upwards [(close r hr).eventually_lt_const (ENNReal.ofReal_pos.mpr hr)] with n hn
  have hdist : levyProkhorovDist (P.map (mz n).aemeasurable).toMeasure
      (P.map (mx n).aemeasurable).toMeasure ≤ r := by
    apply levyProkhorovDist_le_of_forall_le _ _ hr.le
    intro δ B hδ hB
    rw [ProbabilityMeasure.map_apply' _ _ hB,
      ProbabilityMeasure.map_apply' _ _ isOpen_thickening.measurableSet]
    calc
      _ ≤ (P : Measure Ω) ((x n ⁻¹' thickening δ B) ∪ {w | r ≤ dist (x n w) (z n w)}) := by
            apply measure_mono
            intro w hw
            by_cases hw' : r ≤ dist (x n w) (z n w)
            · exact Or.inr hw'
            · exact Or.inl (mem_thickening_iff.mpr ⟨z n w, hw, (lt_of_not_ge hw').trans hδ⟩)
      _ ≤ _ := (measure_union_le _ _).trans
        (add_le_add_left (hn.le.trans (ENNReal.ofReal_le_ofReal hδ.le)) _)
  simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
    (hdist.trans_lt (half_lt_self hε))

/-- A uniform lower quadratic bound and a local uniform drift approximation imply
that the actual optimizer and the quadratic optimizer are close in probability.
The drift approximation is evaluated on deterministic balls. -/
theorem close_optimizers {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (F Q : ℕ → Ω → E → ℝ)
    (x z : ℕ → Ω → E) {c : ℝ} (hc : 0 < c)
    (gap : ∀ n ω y, c*‖y-z n ω‖^2 ≤ Q n ω y - Q n ω (z n ω))
    (convex : ∀ n ω, ConvexOn ℝ univ (F n ω))
    (minim : ∀ n ω y, F n ω (x n ω) ≤ F n ω y)
    (tight : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, P {w | M ≤ ‖z n w‖} ≤ η)
    (approx : ∀ R > 0, ∀ δ > 0, Tendsto (fun n =>
      P {w | ∃ y : E, ‖y‖ ≤ R ∧ δ ≤ |F n w y-Q n w y|}) atTop (𝓝 0)) :
    ∀ r > 0, Tendsto (fun n => P {w | r ≤ dist (x n w) (z n w)}) atTop (𝓝 0) := by
  intro r hr
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  have hη₂ : 0 < η/2 := ENNReal.div_pos_iff.mpr ⟨hη.ne', by norm_num⟩
  obtain ⟨M, hM, htail⟩ := tight (η/2) hη₂
  let δ := c*r^2/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  apply eventually_atTop.mp
  filter_upwards [htail, (approx (M+r) (by positivity) δ hδ).eventually_le_const hη₂]
    with n hn ha
  apply (measure_mono (t := {w | M ≤ ‖z n w‖} ∪
    {w | ∃ y : E, ‖y‖ ≤ M+r ∧ δ ≤ |F n w y-Q n w y|}) ?_).trans
    ((measure_union_le _ _).trans (by simpa using add_le_add hn ha))
  intro w hw
  by_contra hout
  have hz : ‖z n w‖ < M := lt_of_not_ge (fun h => hout (Or.inl h))
  have he (y : E) (hy : ‖y‖ ≤ M+r) : |F n w y-Q n w y| < δ :=
    lt_of_not_ge (fun hh => hout (Or.inr ⟨y, hy, hh⟩))
  have hbar (y : E) (hy : ‖y-z n w‖ = r) : F n w (z n w) < F n w y := by
    have hnorm : ‖y‖ ≤ M+r := by
      have := norm_add_le (y-z n w) (z n w)
      rw [sub_add_cancel, hy] at this
      linarith
    have h₁ := (abs_lt.mp (he y hnorm)).1
    have h₂ := (abs_lt.mp (he (z n w) (by linarith))).2
    have h₃ := gap n w y
    rw [hy] at h₃
    dsimp [δ] at h₁ h₂ hδ
    linarith
  have hs := Intermediate.minimizer_inside_of_boundary _ (convex n w) _ _ (minim n w) hr hbar
  change r ≤ dist (x n w) (z n w) at hw
  rw [dist_eq_norm] at hw
  exact (not_lt_of_ge hw) hs

/-- With a symmetric coercive Hessian, the law of the normalized quantile
estimator follows from the law of the inverse-Hessian score and the local
approximation of the sample criterion. The uniform approximation is in
probability on each fixed ball. -/
theorem quadratic_estimator_limit {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    (P : ProbabilityMeasure Ω) (H : E ≃ₗ[ℝ] (E →ₗ[ℝ] ℝ)) (w : ℕ → Ω → (E →ₗ[ℝ] ℝ))
    {c gapConst : ℝ} (hc : 0 < c) (hGapConst : 0 < gapConst) (symm : ∀ u v, H u v = H v u)
    (coercive : ∀ u : E, gapConst * ‖u‖^2 ≤ H u u) (F : ℕ → Ω → E → ℝ) (x : ℕ → Ω → E)
    (mx : ∀ n, Measurable (x n))
    (convex : ∀ n ω, ConvexOn ℝ univ (F n ω))
    (minim : ∀ n ω y, F n ω (x n ω) ≤ F n ω y)
    (approx : ∀ R > 0, ∀ δ > 0, Tendsto (fun n => (P : Measure Ω) {ω | ∃ y : E,
      ‖y‖ ≤ R ∧ δ ≤ |F n ω y - Intermediate.objective H (w n ω) c y|}) atTop (𝓝 0))
    (ν : ProbabilityMeasure E) :
    let z := fun n ω => Intermediate.solution H (w n ω) c
    ∀ (mz : ∀ n, Measurable (z n)),
      (∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n in atTop, (P : Measure Ω) {ω | M ≤ ‖z n ω‖} ≤ η) →
      Tendsto (fun n => P.map (mz n).aemeasurable) atTop (𝓝 ν) →
      Tendsto (fun n => P.map (mx n).aemeasurable) atTop (𝓝 ν) := by
  intro z mz tight hz
  apply weak_of_close P x z mx mz ν hz
  apply close_optimizers (P : Measure Ω) F (fun n ω => Intermediate.objective H (w n ω) c)
    x z (c := c/2*gapConst) (by positivity) _ convex minim tight approx
  intro n ω y
  have gap := Intermediate.objective_gap H (w n ω) hc.ne' symm (y - z n ω)
  change Intermediate.objective H (w n ω) c (z n ω + (y - z n ω)) -
    Intermediate.objective H (w n ω) c (z n ω) = _ at gap
  rw [add_sub_cancel] at gap
  rw [gap, mul_assoc]
  exact mul_le_mul_of_nonneg_left (coercive _) (by positivity)

end ExtremalQR.StochasticArgmin
