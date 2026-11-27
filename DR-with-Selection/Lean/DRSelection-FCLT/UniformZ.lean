import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For an index type `I`, equip the parameter paths and score paths with the
supremum norm. Giving `I` the discrete topology admits all bounded paths,
including empirical scores with threshold jumps. A continuous linear
left inverse then controls all indices by a single operator norm.

The finite-sample inequality separates the residual at an approximate
score root, the change in the empirical score fluctuation when evaluated at
the fitted path, and the error in linearizing the population score. The last
theorem absorbs a small relative linearization error to obtain both the rate
of the fitted path and its first-order expansion.
-/

open Filter
open scoped Topology BoundedContinuousFunction

namespace DRSelection.UniformZ

variable {I E F : Type*} [TopologicalSpace I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]


noncomputable def oscillation (population empirical : (I →ᵇ E) → (I →ᵇ F)) (fit truth : (I →ᵇ E)) : (I →ᵇ F) :=
  (empirical fit - population fit) - (empirical truth - population truth)

noncomputable def jacobianError (population : (I →ᵇ E) → (I →ᵇ F)) (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (fit truth : (I →ᵇ E)) : (I →ᵇ F) :=
  (population fit - population truth) - J (fit - truth)

/-- Invert the score equation and retain the three errors in its decomposition. -/
theorem expansion_bound (population empirical : (I →ᵇ E) → (I →ᵇ F)) (fit truth : (I →ᵇ E))
    (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (K : (I →ᵇ F) →L[ℝ] (I →ᵇ E)) (inverse : Function.LeftInverse K J)
    (root : population truth = 0) :
    ‖fit - truth + K (empirical truth)‖ ≤ ‖K‖ *
      (‖empirical fit‖ + ‖oscillation population empirical fit truth‖ +
        ‖jacobianError population J fit truth‖) := by
  have iden : J (fit-truth) + empirical truth =
      (empirical fit - oscillation population empirical fit truth) -
        jacobianError population J fit truth := by
    unfold oscillation jacobianError
    rw [root]
    abel
  calc
    ‖fit - truth + K (empirical truth)‖
        = ‖K (J (fit-truth) + empirical truth)‖ := by rw [map_add, inverse]
    _ ≤ ‖K‖ * ‖J (fit-truth) + empirical truth‖ := K.le_opNorm _
    _ ≤ _ := by
      rw [iden]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)

/-- If the relative Taylor error times the inverse norm is at most one half,
the score at the truth and the two empirical errors control the estimation rate. -/
theorem estimation_bound (population empirical : (I →ᵇ E) → (I →ᵇ F)) (fit truth : (I →ᵇ E))
    (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (K : (I →ᵇ F) →L[ℝ] (I →ᵇ E)) (inverse : Function.LeftInverse K J)
    (root : population truth = 0) {η : ℝ}
    (taylor : ‖jacobianError population J fit truth‖ ≤ η * ‖fit - truth‖)
    (small : ‖K‖ * η ≤ 1/2) :
    ‖fit - truth‖ ≤ 2 * ‖K‖ * (‖empirical truth‖ +
      (‖empirical fit‖ + ‖oscillation population empirical fit truth‖)) := by
  have eqn := expansion_bound population empirical fit truth J K inverse root
  have sub := norm_sub_le (fit - truth + K (empirical truth)) (K (empirical truth))
  rw [add_sub_cancel_right] at sub
  have hK := K.le_opNorm (empirical truth)
  have hR := mul_le_mul_of_nonneg_left taylor (norm_nonneg K)
  have hAbs := mul_le_mul_of_nonneg_right small (norm_nonneg (fit-truth))
  nlinarith only [eqn, sub, hK, hR, hAbs]

/-- Fréchet differentiability in the path sup norm yields a vanishing relative
Taylor bound along every uniformly consistent path of estimates. -/
theorem relative_jacobian_error {A : Type*} {l : Filter A}
    (population : (I →ᵇ E) → (I →ᵇ F)) (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (truth : (I →ᵇ E)) (fit : A → (I →ᵇ E))
    (derivative : HasFDerivAt population J truth) (consistent : Tendsto fit l (𝓝 truth)) :
    ∃ η : A → ℝ, Tendsto η l (𝓝 0) ∧ (∀ n, 0 ≤ η n) ∧
      ∀ n, ‖jacobianError population J (fit n) truth‖ ≤ η n * ‖fit n - truth‖ := by
  let η n := ‖fit n - truth‖⁻¹ * ‖jacobianError population J (fit n) truth‖
  refine ⟨η, (hasFDerivAt_iff_tendsto.mp derivative).comp consistent, fun n =>
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _), ?_⟩
  intro n
  by_cases h : fit n = truth
  · simp [h, jacobianError]
  · have hnorm : ‖fit n - truth‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    dsimp [η]
    rw [mul_right_comm, inv_mul_cancel₀ hnorm, one_mul]

/-- A uniform bound on the coordinatewise Taylor remainders gives a Fréchet
derivative of the score map on the space of bounded paths. -/
theorem derivative_of_uniform_remainder (population : (I →ᵇ E) → (I →ᵇ F)) (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (truth : (I →ᵇ E))
    (remainder : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : (I →ᵇ E), ‖f-truth‖ < δ →
      ∀ i, ‖population f i - population truth i - J (f-truth) i‖ ≤ ε * ‖f-truth‖) :
    HasFDerivAt population J truth := by
  apply HasFDerivAtFilter.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hrem⟩ := remainder ε hε
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,fun {f} hf => ?_⟩
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  exact hrem f (by simpa only [dist_eq_norm] using hf)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Uniform equicontinuity on neighborhoods of the truth controls the
empirical-score fluctuation at any uniformly consistent estimated path. -/
theorem oscillation_at_consistent_fit {A : Type*} (l : Filter A)
    (population : (I →ᵇ E) → (I →ᵇ F)) (empirical : A → (I →ᵇ E) → (I →ᵇ F)) (truth : (I →ᵇ E)) (fit : A → (I →ᵇ E))
    (scale : A → ℝ) (nonneg : ∀ n, 0 ≤ scale n) (consistent : Tendsto fit l (𝓝 truth))
    (localControl : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l,
      ∀ f : (I →ᵇ E), ‖f - truth‖ < δ → scale n * ‖oscillation population (empirical n) f truth‖ < ε) :
    Tendsto (fun n => scale n * ‖oscillation population (empirical n) (fit n) truth‖)
      l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hcontrol⟩ := localControl ε hε
  filter_upwards [Metric.tendsto_nhds.mp consistent δ hδ, hcontrol] with n hfit h
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (nonneg n) (norm_nonneg _))]
  exact h (fit n) (by simpa only [dist_eq_norm] using hfit)

/-- At any nonnegative normalization, a bounded normalized score at the truth,
a negligible root residual and a negligible score fluctuation from fitting
give an asymptotically linear expansion in the path sup norm. The same
conclusion gives an explicit eventual bound for the normalized estimator. -/
theorem uniform_expansion {A : Type*} (l : Filter A)
    (population : (I →ᵇ E) → (I →ᵇ F)) (empirical : A → (I →ᵇ E) → (I →ᵇ F)) (truth : (I →ᵇ E)) (fit : A → (I →ᵇ E))
    (J : (I →ᵇ E) →L[ℝ] (I →ᵇ F)) (K : (I →ᵇ F) →L[ℝ] (I →ᵇ E)) (inverse : Function.LeftInverse K J)
    (root : population truth = 0) (derivative : HasFDerivAt population J truth)
    (consistent : Tendsto fit l (𝓝 truth))
    (scale : A → ℝ) (nonneg : ∀ n, 0 ≤ scale n) (B : ℝ)
    (bounded : ∀ᶠ n in l, scale n * ‖empirical n truth‖ ≤ B)
    (rootError : Tendsto (fun n => scale n * ‖empirical n (fit n)‖) l (𝓝 0))
    (equicont : Tendsto (fun n => scale n *
      ‖oscillation population (empirical n) (fit n) truth‖) l (𝓝 0)) :
    (∀ᶠ n in l, scale n * ‖fit n-truth‖ ≤ 2 * ‖K‖ * (B+1)) ∧
    Tendsto (fun n => scale n • (fit n - truth + K (empirical n truth))) l (𝓝 0) := by
  obtain ⟨η, hη, hηnonneg, htaylor⟩ := relative_jacobian_error population J truth fit
    derivative consistent
  let err n := ‖empirical n (fit n)‖ + ‖oscillation population (empirical n) (fit n) truth‖
  have herr : Tendsto (fun n => scale n * err n) l (𝓝 0) := by
    simpa only [err, mul_add, add_zero] using rootError.add equicont
  have hsmall : ∀ᶠ n in l, ‖K‖ * η n ≤ 1/2 := by
    have hm : Tendsto (fun n => ‖K‖ * η n) l (𝓝 0) := by simpa using hη.const_mul ‖K‖
    exact hm.eventually_le_const (by norm_num)
  let C := 2 * ‖K‖ * (B+1)
  have hrate : ∀ᶠ n in l, scale n * ‖fit n-truth‖ ≤ C := by
    filter_upwards [hsmall, bounded, herr.eventually_le_const zero_lt_one] with n hs hb he
    have h := estimation_bound population (empirical n) (fit n) truth J K inverse root
      (htaylor n) hs
    calc
      _ ≤ scale n * (2 * ‖K‖ * (‖empirical n truth‖ + err n)) :=
        mul_le_mul_of_nonneg_left h (nonneg n)
      _ = 2 * ‖K‖ * (scale n * ‖empirical n truth‖ + scale n * err n) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left (add_le_add hb he) (by positivity)
  refine ⟨hrate, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hupper : Tendsto (fun n => ‖K‖ * (scale n * err n + η n * C)) l (𝓝 0) := by
    simpa using (herr.add (hη.mul_const C)).const_mul ‖K‖
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hupper
  filter_upwards [hrate] with n hn
  rw [norm_smul, Real.norm_of_nonneg (nonneg n)]
  have h := expansion_bound population (empirical n) (fit n) truth J K inverse root
  have hrem : scale n * ‖jacobianError population J (fit n) truth‖ ≤ η n * C := by
    calc
      _ ≤ scale n * (η n * ‖fit n-truth‖) := mul_le_mul_of_nonneg_left (htaylor n) (nonneg n)
      _ = η n * (scale n * ‖fit n-truth‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (hηnonneg n)
  calc
    _ ≤ scale n * (‖K‖ * (err n + ‖jacobianError population J (fit n) truth‖)) :=
      mul_le_mul_of_nonneg_left h (nonneg n)
    _ = ‖K‖ * (scale n * err n + scale n * ‖jacobianError population J (fit n) truth‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hrem _) (norm_nonneg _)

end DRSelection.UniformZ
