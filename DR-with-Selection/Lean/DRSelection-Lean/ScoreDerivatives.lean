import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise directional derivatives at fixed covariates. The cell
probabilities are p (selected), q (selected and below the wage threshold),
and p-q (selected and above). The outcome and sorting arguments of q carry
minus signs. Generic one-dimensional kernels allow the same proofs to apply
to each coordinate after multiplication by its covariate. -/
namespace DRSelection.ScoreDerivatives

/-- First-step likelihood derivative. D may in particular be a zero-one indicator. -/
theorem firstScore {p : ℝ → ℝ} {x dp : ℝ} (D : ℝ)
    (hp : HasDerivAt p dp x) (h0 : 0 < p x) (h1 : p x < 1) :
    HasDerivAt (fun t => D * Real.log (p t) + (1-D)*Real.log (1-p t))
      (dp / (p x * (1-p x)) * (D-p x)) x := by
  have h := ((hp.log h0.ne').const_mul D).add
    (((hp.const_sub 1).log (sub_pos.mpr h1).ne').const_mul (1-D))
  convert h using 1
  field_simp [h0.ne', (sub_pos.mpr h1).ne']
  ring

/-- In the second step p stays fixed. Here dq is the *negative* of the
directional derivative of q, as in the paper's outcome indices. -/
theorem secondScore {q : ℝ → ℝ} {x dq : ℝ} (D I p : ℝ)
    (hq : HasDerivAt q (-dq) x) (h0 : 0 < q x) (h1 : q x < p) :
    HasDerivAt (fun t => D*(I*Real.log (q t)+(1-I)*Real.log (p-q t)))
      (D*(q x-p*I)*(dq / (q x*(p-q x)))) x := by
  have h := (((hq.log h0.ne').const_mul I).add
    (((hq.const_sub p).log (sub_pos.mpr h1).ne').const_mul (1-I))).const_mul D
  convert h using 1
  field_simp [h0.ne', (sub_pos.mpr h1).ne']
  ring

/-- Average the selected-below and selected-above contributions at the
true masses q₀ and p₀-q₀. An unselected observation has score zero. -/
theorem meanScore (q₀ p₀ q p G : ℝ) :
    q₀*((q-p)*G)+(p₀-q₀)*(q*G) = (p₀*q-p*q₀)*G := by ring

/-- Derivative of the first score with the distribution of D held fixed.
Setting D to p(x) in the expression gives the expected Hessian at truth. -/
theorem firstJacobian {G p : ℝ → ℝ} {x g dp : ℝ} (D : ℝ)
    (hG : HasDerivAt G g x) (hp : HasDerivAt p dp x) :
    HasDerivAt (fun t => G t*(D-p t)) (g*(D-p x)-G x*dp) x := by
  convert hG.mul (hp.const_sub D) using 1
  ring

/-- Variation of the selection index in either mean second-score row.
G includes the constant link derivative in the sorting row. -/
theorem crossJacobian {p q G : ℝ → ℝ} {x dp dq dG : ℝ} (p₀ q₀ : ℝ)
    (hp : HasDerivAt p dp x) (hq : HasDerivAt q dq x) (hg : HasDerivAt G dG x) :
    HasDerivAt (fun t => (p₀*q t - p t*q₀)*G t)
      ((p₀*dq - dp*q₀)*G x + (p₀*q x-p x*q₀)*dG) x := by
  convert ((hq.const_mul p₀).sub (hp.mul_const q₀)).mul hg using 1

/-- In the threshold column the true below-cell mass has derivative p₀ f,
where f is the density conditional on all covariates and on selection.
The candidate parameters are fixed while taking this derivative. -/
theorem thresholdColumn {q₀ : ℝ → ℝ} {y p₀ f : ℝ} (p q G : ℝ)
    (h : HasDerivAt q₀ (p₀*f) y) :
    HasDerivAt (fun t => (p₀*q-p*q₀ t)*G) (-f*p₀*p*G) y := by
  convert (((h.const_mul p).const_sub (p₀*q)).mul_const G) using 1
  ring

/-- Column for the positive outcome index, which enters q and G with
negative sign. For the second score row G already includes ρ'. -/
theorem outcomeColumn {Q G : ℝ → ℝ} {x qμ Gμ : ℝ} (p₀ q₀ p : ℝ)
    (hq : HasDerivAt Q qμ (-x)) (hg : HasDerivAt G Gμ (-x)) :
    HasDerivAt (fun t => (p₀*Q (-t)-p*q₀)*G (-t))
      (-p₀*qμ*G (-x) - (p₀*Q (-x)-p*q₀)*Gμ) x := by
  have h := (((hq.const_mul p₀).sub_const (p*q₀)).mul hg).comp x (hasDerivAt_neg x)
  convert h using 1
  ring

/-- The sorting index enters the bivariate kernel through -ρ(t).
This gives the upper right entry of the off-truth J₂₂. -/
theorem sortingColumn {ρ Q G : ℝ → ℝ} {x rp qr Gr : ℝ} (p₀ q₀ p : ℝ)
    (hρ : HasDerivAt ρ rp x) (hq : HasDerivAt Q qr (-ρ x))
    (hg : HasDerivAt G Gr (-ρ x)) :
    HasDerivAt (fun t => (p₀*Q (-ρ t)-p*q₀)*G (-ρ t))
      (-p₀*qr*rp*G (-ρ x) - (p₀*Q (-ρ x)-p*q₀)*rp*Gr) x := by
  have h := (((hq.const_mul p₀).sub_const (p*q₀)).mul hg).comp x hρ.neg
  convert h using 1
  ring

/-- The lower right entry also differentiates the link derivative outside
the kernel. Its ρ'' term has a positive residual coefficient. -/
theorem sortingSorting {ρ Q G : ℝ → ℝ} {x rp rpp qr Gr : ℝ} (p₀ q₀ p : ℝ)
    (hρ : HasDerivAt ρ rp x) (hρ' : HasDerivAt (deriv ρ) rpp x)
    (hq : HasDerivAt Q qr (-ρ x)) (hg : HasDerivAt G Gr (-ρ x)) :
    HasDerivAt (fun t => (p₀*Q (-ρ t)-p*q₀)*G (-ρ t)*deriv ρ t)
      (-p₀*qr*rp^2*G (-ρ x) -
       (p₀*Q (-ρ x)-p*q₀)*(rp^2*Gr-rpp*G (-ρ x))) x := by
  have h := (sortingColumn p₀ q₀ p hρ hq hg).mul hρ'
  rw [hρ.deriv] at h
  convert h using 1
  ring

/-- The two negative outcome indices give a symmetric rank-one conditional
information form. Here u,v are the two kernel partials and rp = ρ'. -/
theorem expectedHessian (p q u v rp x₁ x₂ y₁ y₂ : ℝ) :
    let G₂ := u/(q*(p-q))
    let G₃ := v/(q*(p-q))
    (-p*(x₁*(u*G₂*y₁ + v*rp*G₂*y₂) + x₂*(u*rp*G₃*y₁ + v*rp^2*G₃*y₂)))
      = -p/(q*(p-q))*(u*x₁+v*rp*x₂)*(u*y₁+v*rp*y₂) := by
  dsimp
  ring

/-- The two-stage Hessian simplifies at the true parameter because the
conditional mean score is zero there. Along an outcome-index direction,
dq is the (negative) derivative of the below-cell probability. -/
theorem trueOutcomeHessian {Q G : ℝ → ℝ} {x dq dG : ℝ} (p : ℝ)
    (hq : HasDerivAt Q (-dq) x) (hg : HasDerivAt G dG x) :
    HasDerivAt (fun t => (p*Q t-p*Q x)*G t) (-p*dq*G x) x := by
  convert (((hq.const_mul p).sub_const (p*Q x)).mul hg) using 1
  ring

/-- At truth the cross block is the first term of the selection-index
Jacobian. Both p' and q' concern changes in the selection index. -/
theorem trueCrossHessian {p q G : ℝ → ℝ} {x dp dq dG : ℝ}
    (hp : HasDerivAt p dp x) (hq : HasDerivAt q dq x) (hg : HasDerivAt G dG x) :
    HasDerivAt (fun t => (p x*q t - p t*q x)*G t)
      ((p x*dq - dp*q x)*G x) x := by
  simpa using crossJacobian (p x) (q x) hp hq hg

/-- Every scalar index derivative above acts on any parameter direction
by multiplication by its covariate projection. Applying this twice gives
the corresponding XX', XZ', or ZZ' bilinear forms. -/
theorem covariateDirection {f : ℝ → ℝ} {x df : ℝ} (w : ℝ)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => f (x + w*t)) (df*w) 0 := by
  have index : HasDerivAt (fun t : ℝ => x+w*t) w 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul w).const_add x)
  have h : HasDerivAt f df (x+w*0) := by simpa using hf
  exact h.comp 0 index

end DRSelection.ScoreDerivatives

#print axioms DRSelection.ScoreDerivatives.firstScore
#print axioms DRSelection.ScoreDerivatives.secondScore
#print axioms DRSelection.ScoreDerivatives.meanScore
#print axioms DRSelection.ScoreDerivatives.firstJacobian
#print axioms DRSelection.ScoreDerivatives.crossJacobian
#print axioms DRSelection.ScoreDerivatives.thresholdColumn
#print axioms DRSelection.ScoreDerivatives.outcomeColumn
#print axioms DRSelection.ScoreDerivatives.sortingColumn
#print axioms DRSelection.ScoreDerivatives.sortingSorting
#print axioms DRSelection.ScoreDerivatives.expectedHessian
#print axioms DRSelection.ScoreDerivatives.trueOutcomeHessian
#print axioms DRSelection.ScoreDerivatives.trueCrossHessian
#print axioms DRSelection.ScoreDerivatives.covariateDirection
