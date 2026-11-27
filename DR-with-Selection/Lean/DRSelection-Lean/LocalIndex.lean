import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Deterministic ingredients for equation (2.10) and Appendix A.4. -/
namespace DRSelection

/-- Two affine functions ordered at every real argument have the same slope. -/
theorem affine_slopes_eq (a b c d : ℝ) (h : ∀ v : ℝ, a + b * v ≤ c + d * v) :
    b = d := by
  by_contra hne
  have hn : b - d ≠ 0 := sub_ne_zero.mpr hne
  let v := (c - a + 1) / (b - d)
  have hv : (b - d) * v = c - a + 1 := by
    dsimp [v]
    field_simp
  nlinarith [h v]

/-- If the index is ordered across thresholds for every score on the real
line, the slope is constant across thresholds. -/
theorem global_index_slope_rigidity (a b : ℝ → ℝ)
    (h : ∀ v : ℝ, Monotone (fun y => a y + b y * v)) (y z : ℝ) : b y = b z := by
  rcases le_total y z with hyz | hzy
  · exact affine_slopes_eq _ _ _ _ (fun v => h v hyz)
  · exact (affine_slopes_eq _ _ _ _ (fun v => h v hzy)).symm

/-- A strictly increasing CDF link reflects the order of the indices. -/
theorem global_link_slope_rigidity (link : ℝ → ℝ) (hlink : StrictMono link)
    (a b : ℝ → ℝ) (h : ∀ v : ℝ, Monotone (fun y => link (a y + b y * v)))
    (y z : ℝ) : b y = b z := by
  apply global_index_slope_rigidity a b _ y z
  intro v x x' hxx'
  exact hlink.le_iff_le.mp (h v hxx')

/-- The local Gaussian parameter is determined by its index slope in the
interior of the correlation range. -/
theorem correlation_from_slope {r s : ℝ} (hr : 0 < 1 - r^2) (hs : 0 < 1 - s^2)
    (h : -r / Real.sqrt (1-r^2) = -s / Real.sqrt (1-s^2)) : r = s := by
  have hr' := Real.sqrt_pos.2 hr
  have hs' := Real.sqrt_pos.2 hs
  have hx := (div_eq_div_iff hr'.ne' hs'.ne').mp h
  have hsq := congrArg (fun t : ℝ => t^2) hx
  change (-r * Real.sqrt (1-s^2))^2 = (-s * Real.sqrt (1-r^2))^2 at hsq
  rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hr.le] at hsq
  have he : r^2 = s^2 := by nlinarith
  rw [he] at hx
  have heq : (s-r) * Real.sqrt (1-s^2) = 0 := by linarith
  rcases mul_eq_zero.mp heq with h0 | h0
  · linarith
  · exact (hs'.ne' h0).elim

/-- The anchored converse: two differentiable candidates whose derivatives
agree on an open interval agree there once their values agree at one point. -/
theorem anchored_index_converse {F G : ℝ → ℝ} {l u v₀ : ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioo l u))
    (hG : DifferentiableOn ℝ G (Set.Ioo l u))
    (hderiv : Set.EqOn (deriv F) (deriv G) (Set.Ioo l u))
    (hv₀ : v₀ ∈ Set.Ioo l u) (hanchor : F v₀ = G v₀) :
    Set.EqOn F G (Set.Ioo l u) :=
  isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hF hG hderiv hv₀ hanchor

end DRSelection
