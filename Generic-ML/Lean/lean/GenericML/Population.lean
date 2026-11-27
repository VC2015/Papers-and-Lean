import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Population regressions with binary, conditionally randomized treatment.
We integrate over the law of covariates. The conditional arm means and variances
suffice for all linear and quadratic moments used below. -/
open MeasureTheory
namespace GenericML.Population
noncomputable section

inductive Method | wr | ht

/-- Conditional normal equation for a treatment feature v. Here b is the fitted
baseline, f is the fitted effect and y0,y1 are the two conditional outcome means. -/
def armScore (m : Method) (p y0 y1 b f v : ℝ) : ℝ :=
  match m with
  | .wr => (p*(y1-b-(1-p)*f)*(1-p)*v + (1-p)*(y0-b+p*f)*(-p)*v)/(p*(1-p))
  | .ht => p*((y1-b)/p-f)*v + (1-p)*(-(y0-b)/(1-p)-f)*v

theorem reduceScore (m : Method) (p y0 y1 b f v : ℝ) (hp : 0<p) (hq : p<1) :
    armScore m p y0 y1 b f v = (y1-y0-f)*v := by
  have h : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  cases m <;> unfold armScore <;> field_simp [ne_of_gt hp,h] <;> ring

variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

def center (S : Z → ℝ) (z : Z) : ℝ := S z - ∫ t, S t ∂μ

theorem centeredMean (S : Z → ℝ) (intS : Integrable S μ) : (∫ t, center μ S t ∂μ) = 0 := by
  unfold center
  rw [integral_sub intS (integrable_const _)]
  simp

/-- The two normal equations are evaluated as integrals of conditional arm
scores. Both strategies recover the intercept and slope of the centered BLP. -/
theorem blpIdentification (m : Method) (p y0 y1 b S : Z → ℝ)
    (a c : ℝ) (overlap : ∀ᵐ z ∂μ, 0 < p z ∧ p z < 1)
    (iS : Integrable S μ)
    (it : Integrable (fun z => y1 z - y0 z) μ)
    (ic : Integrable (fun z => (y1 z-y0 z)*center μ S z) μ)
    (iv : Integrable (fun z => center μ S z ^ 2) μ)
    (nz : (∫ z, center μ S z^2 ∂μ) ≠ 0)
    (eq0 : (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (a+c*center μ S z) 1 ∂μ) = 0)
    (eq1 : (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (a+c*center μ S z) (center μ S z) ∂μ) = 0) :
    a = ∫ z, y1 z-y0 z ∂μ ∧
    c = (∫ z, ((y1 z-y0 z) - ∫ w, y1 w-y0 w ∂μ)*center μ S z ∂μ) /
        (∫ z, center μ S z^2 ∂μ) := by
  let x := center μ S
  let t := fun z => y1 z-y0 z
  have ix : Integrable x μ := iS.sub (integrable_const _)
  have ex : (∫ z, x z ∂μ) = 0 := centeredMean μ S iS
  change Integrable t μ at it
  change Integrable (fun z => t z*x z) μ at ic
  change Integrable (fun z => x z^2) μ at iv
  have iax : Integrable (fun z => a+c*x z) μ := (integrable_const a).add (ix.const_mul c)
  have itx : Integrable (fun z => t z*x z-a*x z) μ := ic.sub (ix.const_mul a)
  have linear (v : Z → ℝ) :
      (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (a+c*x z) (v z) ∂μ) =
      ∫ z, (t z-(a+c*x z))*(v z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [overlap] with z h using reduceScore m _ _ _ _ _ _ h.1 h.2
  have h0 := linear (fun _ => 1)
  have h1 := linear x
  change (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (a+c*x z) 1 ∂μ) = 0 at eq0
  change (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (a+c*x z) (x z) ∂μ) = 0 at eq1
  rw [h0] at eq0
  rw [h1] at eq1
  simp only [mul_one] at eq0
  rw [integral_sub it iax,
    integral_add (integrable_const a) (ix.const_mul c), integral_const_mul, ex] at eq0
  simp at eq0
  have quad (z : Z) : (t z-(a+c*x z))*x z = t z*x z-a*x z-c*(x z)^2 := by ring
  simp only [quad] at eq1
  rw [integral_sub itx (iv.const_mul c),
    integral_sub ic (ix.const_mul a), integral_const_mul, integral_const_mul, ex] at eq1
  have cov (z : Z) : (t z-(∫ w, t w ∂μ))*x z = t z*x z-(∫ w,t w ∂μ)*x z := by ring
  change a = (∫ z,t z ∂μ) ∧ c = (∫ z,(t z-∫ w,t w ∂μ)*x z ∂μ)/(∫ z,x z^2 ∂μ)
  simp only [cov, integral_sub ic (ix.const_mul _), integral_const_mul, ex, mul_zero, sub_zero]
  exact ⟨by linarith, (eq_div_iff nz).2 (by linarith)⟩

/-- One equation for each group. The fitted value at z is the coefficient of
its assigned group. A positive group probability identifies its conditional mean. -/
theorem gatesIdentification {G : Type*} [DecidableEq G] (m : Method) (p y0 y1 b : Z → ℝ)
    (group : Z → G) (coef : G → ℝ) (g : G)
    (overlap : ∀ᵐ z ∂μ, 0 < p z ∧ p z < 1)
    (hG : MeasurableSet {z | group z = g})
    (pos : μ.real {z | group z = g} ≠ 0)
    (it : IntegrableOn (fun z => y1 z-y0 z) {z | group z = g} μ)
    (normal : (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (coef (group z))
      (if group z = g then 1 else 0) ∂μ) = 0) :
    coef g = (∫ z in {z | group z = g}, y1 z-y0 z ∂μ) / μ.real {z | group z = g} := by
  classical
  let A := {z | group z = g}
  have h : (∫ z, armScore m (p z) (y0 z) (y1 z) (b z) (coef (group z))
      (if group z = g then 1 else 0) ∂μ) =
      ∫ z, A.indicator (fun w => y1 w-y0 w-coef g) z ∂μ := by
    apply integral_congr_ae
    filter_upwards [overlap] with z ho
    rw [reduceScore _ _ _ _ _ _ _ ho.1 ho.2]
    by_cases hg : group z=g <;> simp [A, Set.indicator_apply, hg]
  rw [h, integral_indicator hG, integral_sub it (integrable_const _)] at normal
  simp only [setIntegral_const, smul_eq_mul] at normal
  apply (eq_div_iff pos).2
  change (∫ z in A, y1 z-y0 z ∂μ) - μ.real A * coef g = 0 at normal
  linarith [mul_comm (coef g) (μ.real A)]

end
end GenericML.Population
