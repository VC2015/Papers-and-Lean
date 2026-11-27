import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

open Set Metric
open scoped NNReal Topology
noncomputable section
namespace DRSelection.RootCurve

/-- If the admissible parameters form a compact set, a jointly continuous
score with a unique zero at each threshold has a continuous root curve. -/
theorem continuous_of_unique_root {I E F : Type*} [TopologicalSpace I] [TopologicalSpace E]
    [TopologicalSpace F] [T2Space F] [Zero F] {Θ : Set E} (compact : IsCompact Θ)
    (score : I → E → F) (joint : Continuous (fun z : I × Θ => score z.1 z.2))
    (θ : I → E) (inside : ∀ t, θ t ∈ Θ) (root : ∀ t, score t (θ t) = 0)
    (unique : ∀ t p, p ∈ Θ → score t p = 0 → p = θ t) : Continuous θ := by
  letI : CompactSpace Θ := isCompact_iff_compactSpace.mp compact
  apply continuous_iff_isClosed.mpr
  intro A hA
  let C := {z : I × Θ | score z.1 z.2 = 0} ∩ ((fun z : I × Θ => (z.2 : E)) ⁻¹' A)
  have closed : IsClosed C := (isClosed_eq joint continuous_const).inter
    (hA.preimage (continuous_subtype_val.comp continuous_snd))
  have eq : Prod.fst '' C = θ ⁻¹' A := by
    ext t
    constructor
    · rintro ⟨⟨s,p⟩,⟨hz,ha⟩,rfl⟩
      change θ s ∈ A
      rw [← unique s p p.property hz]
      exact ha
    · intro ht
      exact ⟨(t,⟨θ t,inside t⟩),⟨root t,ht⟩,rfl⟩
  exact eq ▸ isClosedMap_fst_of_compactSpace C closed

variable {I E F : Type*} [PseudoMetricSpace I] [CompactSpace I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded left inverse of a Jacobian bounds its action from below,
including for a rectangular system of population scores. -/
theorem jacobian_lower_of_left_inverse (J : E →L[ℝ] F) (A : F →L[ℝ] E)
    (left : ∀ v, A (J v) = v) {C : ℝ} (pos : 0 < C) (bound : ‖A‖ ≤ C) (v : E) :
    C⁻¹ * ‖v‖ ≤ ‖J v‖ := by
  have h := (A.le_opNorm (J v)).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [left] at h
  simpa [div_eq_inv_mul] using (div_le_iff₀ pos).mpr (by simpa [mul_comm] using h : ‖v‖ ≤ ‖J v‖ * C)

/-- Along the segment joining roots of nearby thresholds, the Jacobian
varies by at most half its uniform lower bound. The mean value inequality
then bounds parameter changes by population score changes. Compactness of
the threshold domain controls pairs beyond the local radius. -/
theorem lipschitz_of_root_segments (θ : I → E) (hc : Continuous θ)
    (score : I → E → F) (J : I → E → E →L[ℝ] F) (root : ∀ t, score t (θ t) = 0)
    {κ L r : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (hr : 0 < r)
    (lower : ∀ t v, κ*‖v‖ ≤ ‖J t (θ t) v‖)
    (time : ∀ t u, ‖score u (θ t)-score t (θ t)‖ ≤ L*dist t u)
    (jac : ∀ t u, dist t u < r → ∀ z ∈ segment ℝ (θ u) (θ t),
      HasFDerivWithinAt (score u) (J u z) (segment ℝ (θ u) (θ t)) z ∧ ‖J u z - J u (θ u)‖ ≤ κ/2) :
    ∃ C : ℝ≥0, LipschitzWith C θ := by
  obtain ⟨R,hR,bounded⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  let C := max (2*L/κ) (2*R/r)
  have Cpos : 0 ≤ C := (div_nonneg (mul_nonneg (by norm_num) hL) hκ.le).trans (le_max_left _ _)
  refine ⟨⟨C,Cpos⟩,LipschitzWith.of_dist_le_mul (fun t u => ?_)⟩
  change dist (θ t) (θ u) ≤ C*dist t u
  by_cases close : dist t u < r
  · have h := (convex_segment (θ u) (θ t)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (jac t u close z hz).1) (fun z hz => (jac t u close z hz).2)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [root u,sub_zero] at h
    have move := time t u
    rw [root t,sub_zero] at move
    have gap := norm_sub_norm_le (J u (θ u) (θ t-θ u)) (score u (θ t))
    rw [norm_sub_rev] at gap
    have low := lower u (θ t-θ u)
    have step : ‖θ t-θ u‖ ≤ (2*L/κ)*dist t u := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
      linarith
    rw [dist_eq_norm]
    exact step.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have bt := bounded (θ t) ⟨t,rfl⟩
    have bu := bounded (θ u) ⟨u,rfl⟩
    calc
      dist (θ t) (θ u) ≤ 2*R := by rw [dist_eq_norm]; linarith [norm_sub_le (θ t) (θ u)]
      _ = (2*R/r)*r := (div_mul_cancel₀ _ hr.ne').symm
      _ ≤ (2*R/r)*dist t u := mul_le_mul_of_nonneg_left (le_of_not_gt close) (by positivity)
      _ ≤ C*dist t u := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Joint continuity and global identification on a compact parameter set
give a continuous root. If that set is convex and the population Jacobian
is jointly continuous on it, nearby root segments satisfy the preceding
mean value bound. Only the score at a root needs a threshold Lipschitz bound. -/
theorem lipschitz_of_identified_roots {Θ : Set E} (compact : IsCompact Θ) (convex : Convex ℝ Θ)
    (θ : I → E) (inside : ∀ t, θ t ∈ Θ)
    (score : I → E → F) (joint : Continuous (fun z : I × Θ => score z.1 z.2))
    (root : ∀ t, score t (θ t) = 0) (unique : ∀ t p, p ∈ Θ → score t p = 0 → p = θ t)
    (J : I → E → E →L[ℝ] F) (continuousJ : Continuous (fun z : I × Θ => J z.1 z.2))
    (deriv : ∀ t z, z ∈ Θ → HasFDerivWithinAt (score t) (J t z) Θ z)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) (lower : ∀ t v, κ*‖v‖ ≤ ‖J t (θ t) v‖)
    (time : ∀ t u, ‖score u (θ t)-score t (θ t)‖ ≤ L*dist t u) :
    ∃ C : ℝ≥0, LipschitzWith C θ := by
  letI : CompactSpace Θ := isCompact_iff_compactSpace.mp compact
  have hc := continuous_of_unique_root compact score joint θ inside root unique
  obtain ⟨η,hη,jclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous continuousJ) (κ/2) (half_pos hκ)
  obtain ⟨r,hr,roots⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) η hη
  apply lipschitz_of_root_segments θ hc score J root hκ hL hr lower time
  intro t u ht z hz
  have seg : segment ℝ (θ u) (θ t) ⊆ Θ := convex.segment_subset (inside u) (inside t)
  refine ⟨(deriv u z (seg hz)).mono seg,?_⟩
  have hball : segment ℝ (θ u) (θ t) ⊆ Metric.ball (θ u) η :=
    (convex_ball _ _).segment_subset (Metric.mem_ball_self hη) (Metric.mem_ball.mpr (roots ht))
  have hdist : dist ((u,⟨z,seg hz⟩) : I × Θ) (u,⟨θ u,inside u⟩) < η := by
    simpa only [Prod.dist_eq,dist_self,Subtype.dist_eq,max_eq_right dist_nonneg] using Metric.mem_ball.mp (hball hz)
  exact (jclose hdist).le

end DRSelection.RootCurve
