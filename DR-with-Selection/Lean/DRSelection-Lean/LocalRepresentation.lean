import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

/-! # The scalar identification argument for the local Gaussian representation

At a fixed threshold pair let `u` and `v` denote the marginal probabilities
and let `w` denote the joint probability. In the paper the curve `C` sends
a correlation to the corresponding bivariate Gaussian joint probability.
Its continuity, endpoint values and (for interior margins) positive interior
derivative are explicit hypotheses. The arguments below establish the
existence and uniqueness conclusions from these analytic properties.
-/

namespace DRSelection.LocalRepresentation

open Set

/-- The Fréchet bounds and the two endpoint identities guarantee existence. -/
theorem exists_correlation {u v w : ℝ} {C : ℝ → ℝ}
    (hcont : ContinuousOn C (Icc (-1) 1))
    (hneg : C (-1) = max (u + v - 1) 0) (hpos : C 1 = min u v)
    (hlower : max (u + v - 1) 0 ≤ w) (hupper : w ≤ min u v) :
    ∃ r ∈ Icc (-1 : ℝ) 1, C r = w := by
  have hw : w ∈ Icc (C (-1)) (C 1) := by
    rw [hneg, hpos]
    exact ⟨hlower, hupper⟩
  exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont hw

/-- At interior margins the positive derivative gives uniqueness even if the
point realizing the joint probability is an endpoint correlation. -/
theorem existsUnique_correlation {u v w : ℝ} {C : ℝ → ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn C (Icc (-1) 1))
    (hneg : C (-1) = max (u + v - 1) 0) (hpos : C 1 = min u v)
    (hderiv : u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
      ∀ r ∈ Ioo (-1 : ℝ) 1, 0 < deriv C r)
    (hlower : max (u + v - 1) 0 ≤ w) (hupper : w ≤ min u v) :
    ∃! r : ℝ, r ∈ Icc (-1 : ℝ) 1 ∧ C r = w := by
  obtain ⟨r, hr, hrw⟩ := exists_correlation hcont hneg hpos hlower hupper
  have hmono : StrictMonoOn C (Icc (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    simpa only [interior_Icc] using hderiv hu hv
  refine ⟨r, ⟨hr, hrw⟩, ?_⟩
  intro t ht
  exact hmono.injOn ht.1 hr (ht.2.trans hrw.symm)

end DRSelection.LocalRepresentation
