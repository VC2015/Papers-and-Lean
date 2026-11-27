import GenericML.BlockComparisons
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Ring.Invertible

/-! Pathwise comparison of the least-squares normal equations and the cluster
sandwich in Corollary J.1. The square root of a contrast sandwich is the
root-mean-square of its fitted scalar influence scores. -/
open Finset Filter
open scoped Topology
namespace GenericML.ComparisonFit
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {g : ℕ}
abbrev End (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

/-- All quantities needed from an observed village regression. Its score is
taken at the coefficient `b` whose contrast is the target. -/
structure Fit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℕ) where
  K : Fin g → End E
  u : Fin g → E
  b : E

def root (g : ℕ) := Real.sqrt (g:ℝ)
def rms {F : Type*} [NormedAddCommGroup F] (v : Fin g → F) :=
  ‖((WithLp.equiv 2 _).symm v : PiLp 2 (fun _ => F))‖ / root g

theorem rms_formula {F : Type*} [NormedAddCommGroup F] (v : Fin g → F) :
    rms v = Real.sqrt ((∑ i, ‖v i‖^2) / (g:ℝ)) := by
  rw [rms, PiLp.norm_eq_of_L2, root, Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

theorem rms_sub {F : Type*} [NormedAddCommGroup F] (v w : Fin g → F) :
    |rms v-rms w| ≤ rms (fun i => v i-w i) := by
  dsimp only [rms]
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ root g from Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)

theorem rms_map_bound {F H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H]
    (v : Fin g → F) (w : Fin g → H) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ‖v i‖ ≤ C*‖w i‖) : rms v ≤ C*rms w := by
  have b := sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  simp only [mul_pow, ←mul_sum] at b
  rw [rms_formula, rms_formula, ← Real.sqrt_sq hc, ←Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right b (Nat.cast_nonneg _)

theorem rms_le_const {F : Type*} [NormedAddCommGroup F] (v : Fin g → F) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, ‖v i‖ ≤ C) : rms v ≤ C := by
  rcases eq_or_ne g 0 with rfl|hg
  · simpa [rms_formula] using hc
  rw [rms_formula, ← Real.sqrt_sq hc]
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hg : 0 < (g:ℝ))).mpr
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)

namespace Fit
def gram (f : Fit E g) : End E := (g:ℝ)⁻¹ • ∑ i, f.K i
def inv (f : Fit E g) : End E := Ring.inverse f.gram
def score (f : Fit E g) := (root g)⁻¹ • ∑ i, f.u i
def fitted (f : Fit E g) := f.inv (f.gram f.b + (g:ℝ)⁻¹ • ∑ i, f.u i)
def shift (f : Fit E g) := f.fitted-f.b
def scaled (f : Fit E g) := root g • f.shift
def residual (f : Fit E g) (i : Fin g) := f.u i - f.K i f.shift
def scale (f : Fit E g) (a : E →L[ℝ] ℝ) := rms (fun i => a (f.inv (f.residual i)))
def stat (f : Fit E g) (a : E →L[ℝ] ℝ) := a f.scaled / f.scale a

theorem scale_formula (f : Fit E g) (a : E →L[ℝ] ℝ) :
    f.scale a = Real.sqrt ((∑ i, (a (f.inv (f.residual i)))^2) / (g:ℝ)) := by
  simp [scale,rms_formula,Real.norm_eq_abs,sq_abs]

theorem unit_of_scale_pos (f : Fit E g) (a : E →L[ℝ] ℝ) (h : 0 < f.scale a) :
    IsUnit f.gram := by
  by_contra hQ
  simp [scale_formula,inv,Ring.inverse_non_unit _ hQ] at h

theorem normal_equation (f : Fit E g) (h : IsUnit f.gram) : f.scaled = f.inv f.score := by
  have iden : f.inv (f.gram f.b) = f.b := by
    change (Ring.inverse f.gram * f.gram) f.b = _
    rw [Ring.inverse_mul_cancel _ h]; rfl
  have coef : root g*(g:ℝ)⁻¹ = (root g)⁻¹ := by
    rcases eq_or_ne g 0 with rfl|hg
    · simp [root]
    have hp : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
    dsimp only [root]
    field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
  simp only [scaled,shift,fitted, map_add,iden,add_sub_cancel_left,score,map_smul,
    smul_smul,coef]

theorem shift_scaled (f : Fit E g) (hg : 0 < root g) : f.shift = (root g)⁻¹ • f.scaled := by
  simp [scaled, smul_smul, hg.ne']

theorem rms_project (f : Fit E g) (a : E →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ i, ‖f.K i‖ ≤ M) :
    |f.scale a - rms (fun i => a (f.inv (f.u i)))| ≤ ‖a‖ * ‖f.inv‖ * M * ‖f.shift‖ := by
  apply (rms_sub _ _).trans
  apply rms_le_const _ (by positivity)
  intro i
  have h := (a.le_opNorm (f.inv (f.K i f.shift))).trans
    (mul_le_mul_of_nonneg_left ((f.inv.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (((f.K i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
  simpa [residual, mul_assoc] using h

theorem rms_raw (f h : Fit E g) (a : E →L[ℝ] ℝ) :
    |rms (fun i => a (f.inv (f.u i))) - rms (fun i => a (h.inv (h.u i)))| ≤
      (‖a‖*‖f.inv‖)*rms (fun i => f.u i-h.u i) +
      (‖a‖*‖f.inv-h.inv‖)*rms h.u := by
  let mid := rms (fun i => a (f.inv (h.u i)))
  have one : |rms (fun i => a (f.inv (f.u i)))-mid| ≤ _ := (rms_sub _ _).trans
    (rms_map_bound _ (fun i => f.u i-h.u i) (C:=‖a‖*‖f.inv‖) (by positivity) (fun i => by
      simpa only [map_sub,mul_assoc] using (a.le_opNorm (f.inv (f.u i-h.u i))).trans (mul_le_mul_of_nonneg_left (f.inv.le_opNorm _) (norm_nonneg _))))
  have two : |mid-rms (fun i => a (h.inv (h.u i)))| ≤ _ := (rms_sub _ _).trans
    (rms_map_bound _ h.u (C:=‖a‖*‖f.inv-h.inv‖) (by positivity) (fun i => by
      rw [←map_sub]
      change ‖a ((f.inv-h.inv) (h.u i))‖ ≤ _
      simpa [mul_assoc] using (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((f.inv-h.inv).le_opNorm _) (norm_nonneg _))))
  exact (abs_sub_le _ mid _).trans (add_le_add one two)
end Fit
end
end GenericML.ComparisonFit
