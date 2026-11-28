import ExtremalQR.Extreme
import ExtremalQR.Centering

/-! The Fréchet criterion in (4.9) may be infinite on its boundary.
The lower bound of epi-convergence and a recovery sequence at the unique
minimizer still suffice. Convex sample sublevels localize every minimizer;
no compact containment of the estimators is assumed. -/

open Filter Set Metric
open scoped Topology
namespace ExtremalQR.Extreme

/-- The deterministic argmin step in Theorem 4.1, including an
extended-real limit. The two convergence hypotheses need only a recovery
sequence at the minimizer and the usual sequential lower bound. -/
theorem argmin_of_epi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (q : ℕ → E → ℝ) (Q : E → EReal) (c : E) (x base : ℕ → E)
    (unique : ∀ z, z ≠ c → Q c < Q z)
    (lower : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (u : ℕ → E) (z : E),
      Tendsto u atTop (𝓝 z) → Q z ≤ liminf (fun j => (q (φ j) (u j) : EReal)) atTop)
    (recovery : Tendsto base atTop (𝓝 c))
    (values : Tendsto (fun n => (q n (base n) : EReal)) atTop (𝓝 (Q c)))
    (convex : ∀ n, Convex ℝ {z | q n z ≤ q n (base n)})
    (minimizes : ∀ n, q n (x n) ≤ q n (base n)) : Tendsto x atTop (𝓝 c) := by
  classical
  have barrier (r : ℝ) (hr : 0 < r) :
      ∀ᶠ n in atTop, ∀ v : E, ‖v‖ = r → q n (base n) < q n (base n + v) := by
    by_contra hn
    have bad : ∃ᶠ n in atTop, ∃ v : E, ‖v‖ = r ∧ q n (base n + v) ≤ q n (base n) := by
      simpa only [Filter.Frequently, not_exists, not_and, not_le] using hn
    obtain ⟨φ, hφ, select⟩ := extraction_of_frequently_atTop bad
    choose v hv hq using select
    obtain ⟨v', hs, ψ, hψ, hv'⟩ := (isCompact_sphere (0:E) r).tendsto_subseq
      (fun j => show v j ∈ sphere (0:E) r by simpa using hv j)
    have hv0 : v' ≠ 0 := by
      intro eq
      exact hr.ne (by simpa [eq] using hs)
    let θ := φ ∘ ψ
    have hθ : StrictMono θ := hφ.comp hψ
    have converges := (recovery.comp hθ.tendsto_atTop).add hv'
    have hlo := lower θ hθ (fun j => base (θ j) + v (ψ j)) (c+v') converges
    have hup : liminf (fun j => (q (θ j) (base (θ j) + v (ψ j)) : EReal)) atTop ≤
        liminf (fun j => (q (θ j) (base (θ j)) : EReal)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j => EReal.coe_le_coe_iff.mpr (hq (ψ j)))
    have heq := (values.comp hθ.tendsto_atTop).liminf_eq
    exact (not_lt_of_ge (hlo.trans (hup.trans heq.le))) (unique _ (by simpa using hv0))
  have close : Tendsto (fun n => x n - base n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [barrier r hr] with n hn
    rw [dist_zero_right]
    apply sublevel_inside_sphere (q n) (base n) r hr (convex n) _ (minimizes n)
    intro z hz
    simpa only [add_sub_cancel] using hn (z - base n) hz
  simpa using close.add recovery

open MeasureTheory TopologicalSpace

/-- On a common realization of the criteria, the epi lower bounds and recovery
sequences imply the joint weak law at finitely many ranks. Deterministic
population centerings then give the centered joint law in (4.10). -/
theorem joint_laws_of_epi {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {l : ℕ} (P : ProbabilityMeasure Ω)
    (q : Fin l → ℕ → Ω → E → ℝ) (Q : Fin l → Ω → E → EReal)
    (x base : ℕ → Ω → Fin l → E) (c : Ω → Fin l → E)
    (mx : ∀ n, Measurable (x n)) (mc : Measurable c)
    (conditions : ∀ᵐ w ∂P.toMeasure, ∀ i,
      (∀ z, z ≠ c w i → Q i w (c w i) < Q i w z) ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (u : ℕ → E) (z : E),
        Tendsto u atTop (𝓝 z) → Q i w z ≤ liminf (fun j => (q i (φ j) w (u j) : EReal)) atTop) ∧
      Tendsto (fun n => base n w i) atTop (𝓝 (c w i)) ∧
      Tendsto (fun n => (q i n w (base n w i) : EReal)) atTop (𝓝 (Q i w (c w i))) ∧
      (∀ n, Convex ℝ {z | q i n w z ≤ q i n w (base n w i)}) ∧
      (∀ n, q i n w (x n w i) ≤ q i n w (base n w i)))
    (shift : ℕ → Fin l → E) (η : Fin l → E) (hs : Tendsto shift atTop (𝓝 η)) :
    let laws := fun n => P.map (mx n).aemeasurable
    let limit := P.map mc.aemeasurable
    Tendsto laws atTop (𝓝 limit) ∧
      Tendsto (fun n => Centering.center (laws n) (shift n)) atTop (𝓝 (Centering.center limit η)) := by
  intro laws limit
  have path : ∀ᵐ w ∂P.toMeasure, Tendsto (fun n => x n w) atTop (𝓝 (c w)) := by
    filter_upwards [conditions] with w hw
    apply tendsto_pi_nhds.mpr
    intro i
    obtain ⟨hu, hl, hr, hv, hc, hm⟩ := hw i
    exact argmin_of_epi (fun n => q i n w) (Q i w) _ _ _ hu hl hr hv hc hm
  have weak : Tendsto laws atTop (𝓝 limit) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun n => ∫ z, f z ∂(P.toMeasure.map (x n))) atTop
      (𝓝 (∫ z, f z ∂(P.toMeasure.map c)))
    simp only [integral_map (mx _).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map mc.aemeasurable f.continuous.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp (mx n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => ae_of_all _ fun w => f.norm_coe_le_norm _
    · exact path.mono fun w hw => f.continuous.continuousAt.tendsto.comp hw
  exact ⟨weak, Centering.tendsto_center weak hs⟩

end ExtremalQR.Extreme
