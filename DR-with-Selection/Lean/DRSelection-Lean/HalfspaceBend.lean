import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! A linear change of variables on one side of a hyperplane differs from
the identity by a rank-one map when it fixes the hyperplane. The resulting
two-piece map has an explicit inverse if it preserves the sign of the
normal coordinate. Both directions are globally Lipschitz. -/
open Filter Set
open scoped NNReal Topology
noncomputable section
namespace DRSelection.OrientedSeam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the rank-one correction on the positive halfspace. -/
noncomputable def bend (n : E →L[ℝ] ℝ) (w x : E) : E := x + max 0 (n x) • w

/-- A positive scale preserves the orientation of the normal coordinate. -/
private theorem positivePart_bend (n : E →L[ℝ] ℝ) (w x : E) (hc : 0 < 1+n w) :
    max 0 (n (bend n w x)) = (1 + n w) * max 0 (n x) := by
  unfold bend
  rw [map_add,map_smul,smul_eq_mul]
  rcases le_total (n x) 0 with h|h
  · simp [max_eq_left h]
  · rw [max_eq_right h, ← show (1+n w)*(n x) = n x + n x*n w by ring,
        max_eq_right (mul_nonneg hc.le h)]

/-- An explicit inverse reverses the displacement in the positive
halfspace and divides it by the normal scale. -/
noncomputable def unbend (n : E →L[ℝ] ℝ) (w x : E) : E :=
  x - max 0 (n x) • ((1+n w)⁻¹ • w)

private theorem positivePart_unbend (n : E →L[ℝ] ℝ) (w x : E) (hc : 0 < 1+n w) :
    max 0 (n (unbend n w x)) = (1+n w)⁻¹ * max 0 (n x) := by
  unfold unbend
  simp only [map_sub,map_smul,smul_eq_mul]
  rcases le_total (n x) 0 with h|h
  · simp [max_eq_left h]
  · have eq : n x - n x*((1+n w)⁻¹*n w) = (1+n w)⁻¹*n x := by
      field_simp [hc.ne']; ring
    rw [max_eq_right h,eq,max_eq_right (mul_nonneg (inv_pos.mpr hc).le h)]

theorem unbend_bend (n : E →L[ℝ] ℝ) (w x : E) (hc : 0 < 1+n w) : unbend n w (bend n w x) = x := by
  rw [unbend,positivePart_bend n w x hc,smul_smul,show (1+n w)*max 0 (n x)*(1+n w)⁻¹ = max 0 (n x) by field_simp]
  simp [bend]

theorem bend_unbend (n : E →L[ℝ] ℝ) (w x : E) (hc : 0 < 1+n w) : bend n w (unbend n w x) = x := by
  rw [bend,positivePart_unbend n w x hc,unbend,smul_smul,mul_comm (1+n w)⁻¹]
  abel

theorem bend_lipschitz (n : E →L[ℝ] ℝ) (w : E) : ∃ K : ℝ≥0, LipschitzWith K (bend n w) := by
  let line := ContinuousLinearMap.toSpanSingleton ℝ w
  exact ⟨_,LipschitzWith.id.add (line.lipschitz.comp (n.lipschitz.const_max 0))⟩

theorem unbend_lipschitz (n : E →L[ℝ] ℝ) (w : E) : ∃ K : ℝ≥0, LipschitzWith K (unbend n w) := by
  let line := ContinuousLinearMap.toSpanSingleton ℝ ((1+n w)⁻¹ • w)
  exact ⟨_,LipschitzWith.id.sub (line.lipschitz.comp (n.lipschitz.const_max 0))⟩

noncomputable def bendHomeomorph (n : E →L[ℝ] ℝ) (w : E) (hc : 0 < 1+n w) : E ≃ₜ E where
  toFun := bend n w
  invFun := unbend n w
  left_inv := fun x => unbend_bend n w x hc
  right_inv := fun x => bend_unbend n w x hc
  continuous_toFun := (bend_lipschitz n w).choose_spec.continuous
  continuous_invFun := (unbend_lipschitz n w).choose_spec.continuous

end DRSelection.OrientedSeam
