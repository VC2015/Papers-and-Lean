import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The difference between the influence scores for strategies A and B, and
an exact randomized experiment with unequal first-order variances. -/
namespace GenericML.StrategyComparison

theorem scoreDifference (y a b f p D : ℝ) (hp : 0<p) (hq : p<1) (binary : D=0 ∨ D=1) :
    let H := (D-p)/(p*(1-p))
    H*(y-a-(D-p)*f) - (H*(y-b)-f) = H*(b-a+(2*p-1)*f) := by
  have hc : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  rcases binary with rfl | rfl <;> dsimp <;> field_simp [hp.ne',hc] <;> ring

/-- The two effect influence scores agree under the baseline identity of Appendix A. -/
theorem scoreAgreement (y a b f p D : ℝ) (hp : 0 < p) (hq : p < 1)
    (binary : D = 0 ∨ D = 1) (centering : b-a = (1-2*p)*f) :
    let H := (D-p)/(p*(1-p))
    H*(y-a-(D-p)*f) = H*(y-b)-f := by
  have h := scoreDifference y a b f p D hp hq binary
  dsimp only at h ⊢
  rw [centering] at h
  linear_combination h

private def sign (b : Bool) : ℚ := if b then 1 else -1
private def prob (stratum : Bool) : ℚ := if stratum then 1/4 else 1/2
private def dval (d : Bool) : ℚ := if d then 1 else 0
private def fair (f : Bool → ℚ) : ℚ := (f true+f false)/2

/-- Three independent fair covariates index propensity stratum, B and S.
Treatment is conditionally Bernoulli given the stratum. -/
private def expect (f : Bool → Bool → Bool → Bool → ℚ) : ℚ :=
  fair fun t => fair fun b => fair fun s =>
    prob t*f t b s true + (1-prob t)*f t b s false

private def w (t : Bool) := 1/(prob t*(1-prob t))
private def h (t d : Bool) := (dval d-prob t)*w t
private def y (b d : Bool) := dval d*sign b
private def resA (_t b _s d : Bool) : ℚ := y b d - (5/14)*sign b
private def resB (t b _s d : Bool) : ℚ := h t d*(y b d-(9/14)*sign b)
private def phiA (t b s d : Bool) := h t d*resA t b s d
private def phiB (t b s d : Bool) := resB t b s d

private def nuisance (j : Fin 4) (t b s : Bool) : ℚ :=
  if j.val=0 then 1 else if j.val=1 then sign b else if j.val=2 then prob t else prob t*sign s
private def feat (j : Fin 2) (s : Bool) : ℚ := if j=0 then 1 else sign s

/-- All six A and B population normal equations vanish at the stated baseline
coefficients and zero treatment coefficients. -/
theorem exampleNormalEquations :
    (∀ j : Fin 4, expect (fun t b s d => w t*resA t b s d*nuisance j t b s) = 0 ∧
      expect (fun t b s d => resB t b s d*h t d*nuisance j t b s) = 0) ∧
    (∀ j : Fin 2, expect (fun t b s d => phiA t b s d*feat j s) = 0 ∧
      expect (fun t b s d => phiB t b s d*feat j s) = 0) := by
  norm_num [Fin.forall_fin_succ,Fin.val_succ,expect,fair,phiA,phiB,resA,resB,nuisance,feat,sign,prob,dval,y,h,w]

/-- The first treatment coefficient's inverse population Gram block is the
identity. Its centered influence scores have a positive variance difference. -/
theorem exampleVarianceDifference :
    (∀ i j : Fin 2, expect (fun _ _ s _ => feat i s*feat j s) = if i=j then 1 else 0) ∧
    expect phiA=0 ∧ expect phiB=0 ∧
    expect (fun t b s d => (phiA t b s d-phiB t b s d)^2) = 8/21 ∧
    expect (fun t b s d => (phiA t b s d)^2) - expect (fun t b s d => (phiB t b s d)^2) = 8/21 := by
  norm_num [Fin.forall_fin_succ,Fin.val_succ,expect,fair,phiA,phiB,resA,resB,nuisance,feat,sign,prob,dval,y,h,w]

end GenericML.StrategyComparison
