import ConditionZLinearization
import ImplicitRoot

/-! Lemma E.1. At a root the score Jacobian in the parameter is nonsingular.
The implicit map therefore attains nearby levels. Compactness also forces
every solution at a nearby level to be close to the unique zero, uniformly
over the thresholds. These two facts give the two-sided Hausdorff limit. -/

open Set Filter Metric
open scoped Topology
namespace DRSelection.ConditionZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The four parts of Condition Z in the notation of the paper. In the
Hausdorff statement we include nonemptiness for every sufficiently small
level, so the distance never relies on a convention for empty fibers. -/
structure Conditions (T : Set ℝ) (K : Set E) (Ψ : ℝ × E → E) (θ : ℝ → E)
    (A : ℝ → E →L[ℝ] E) : Prop where
  uniqueRoot : ∀ t ∈ T, level K Ψ t 0 = {θ t}
  compactNeighborhood : ∃ δ > 0, IsCompact (⋃ t ∈ T, closedBall (θ t) δ) ∧
    (⋃ t ∈ T, closedBall (θ t) δ) ⊆ K
  inverseContinuous : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ T, ∀ x : E, ‖x‖ < δ →
    (level K Ψ t x).Nonempty ∧ hausdorffDist (level K Ψ t x) (level K Ψ t 0) < ε
  expansion : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ T, ∀ s : ℝ, 0 < s → s < δ →
    ∀ v : E, ‖v‖ = 1 → ‖s⁻¹ • (Ψ (t,θ t+s • v)-Ψ (t,θ t))-A t v‖ < ε
  jacobianLower : ∃ c > 0, ∀ t ∈ T, ∀ v : E, c * ‖v‖ ≤ ‖A t v‖
  continuousRoot : ContinuousOn θ T
  continuousJacobian : ContinuousOn A T

private theorem lower_of_unit (A : E →L[ℝ] E) (c : ℝ)
    (lower : ∀ v : E, ‖v‖ = 1 → c ≤ ‖A v‖) (v : E) : c * ‖v‖ ≤ ‖A v‖ := by
  by_cases hz : v = 0
  · simp [hz]
  · have hp := norm_pos_iff.mpr hz
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),hp.ne']
    have h := lower _ hn
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul] at h
    exact (le_div_iff₀ hp).mp h

/-- A continuous score on the feasible compact sets has a unique interior zero
at each threshold. If its joint derivative exists in a neighborhood of each
root, is continuous at the root, and its parameter block is uniformly bounded
below on unit vectors, then all four parts of Condition Z hold and the root
curve is continuously differentiable on the threshold set. -/
theorem sufficient_condition_and_root [FiniteDimensional ℝ E]
    (T : Set ℝ) (hT : IsCompact T) (K : Set E) (hK : IsCompact K)
    (Ψ : ℝ × E → E) (hΨ : ContinuousOn Ψ (T ×ˢ K)) (θ : ℝ → E)
    (inside : ∀ t ∈ T, θ t ∈ interior K) (root : ∀ t ∈ T, Ψ (t,θ t) = 0)
    (unique : ∀ t ∈ T, ∀ u ∈ K, Ψ (t,u) = 0 → u = θ t)
    (J : ℝ × E → (ℝ × E →L[ℝ] E))
    (der : ∀ t ∈ T, ∀ᶠ p in 𝓝 (t,θ t), HasFDerivAt Ψ (J p) p)
    (hJ : ∀ t ∈ T, ContinuousAt J (t,θ t))
    {c : ℝ} (hc : 0 < c) (lower : ∀ t ∈ T, ∀ v : E, ‖v‖ = 1 → c ≤ ‖J (t,θ t) (0,v)‖) :
    Conditions T K Ψ θ (parameterDerivative J θ) ∧ ContDiffOn ℝ 1 θ T := by
  have valid (t : ℝ) (ht : t ∈ T) : θ t ∈ K ∧ Ψ (t,θ t) = 0 := ⟨interior_subset (inside t ht),root t ht⟩
  have curve := root_continuous hT hK hΨ valid unique
  have hl (t : ℝ) (ht : t ∈ T) (v : E) : c * ‖v‖ ≤ ‖J (t,θ t) (0,v)‖ :=
    lower_of_unit (parameterDerivative J θ t) c (lower t ht) v
  obtain ⟨η,hη,sol⟩ := uniformly_attained hT (fun t ht =>
    ImplicitRoot.nearby_levels_attained Ψ J (inside t ht) (root t ht) (der t ht) (hJ t ht) hc (hl t ht))
  refine ⟨⟨fun _ ht => zero_level valid unique ht, compact_tube hT curve inside, ?_,
    fun _ hε => unit_direction_expansion hT curve der hJ hε,⟨c,hc,hl⟩,curve,partial_continuous curve hJ⟩,
    ImplicitRoot.contDiffOn_root Ψ J θ curve root der hJ hc hl⟩
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := inverse_on_attained_levels hT hK hΨ valid unique hε
  refine ⟨min η δ, lt_min hη hδ, ?_⟩
  intro t ht x hx
  obtain ⟨hxη,hxδ⟩ := lt_min_iff.mp hx
  exact ⟨sol t ht x hxη,near t ht x hxδ (sol t ht x hxη)⟩

end DRSelection.ConditionZ
