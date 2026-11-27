import GenericML.ArmIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Classical OLS on a baseline proxy and the centered treatment interaction.
In L² of the covariate law each inner product is an ordinary product moment.
The two components of an arm pair give its control and treated values. -/
open MeasureTheory ProbabilityTheory GenericML.Population
open scoped ProbabilityTheory
open scoped RealInnerProductSpace
namespace GenericML.ClassicalOLS
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Design (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  p : ℝ
  interior : 0 < p ∧ p < 1
  one : H
  B : H
  S : H
  normalized : ⟪one,one⟫ = 1
  centeredB : ⟪B,one⟫ = 0
  centeredS : ⟪S,one⟫ = 0
  variesB : B ≠ 0
  variesS : S ≠ 0

/-- The covariate law supplies the constant regressor and interprets centering
as zero ordinary mean. B and S here are the already-centered proxy functions. -/
def covariateDesign {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0<p ∧ p<1) (B S : Z →₂[μ] ℝ)
    (hb : (∫ z,B z ∂μ)=0) (hs : (∫ z,S z ∂μ)=0) (nb : B≠0) (ns : S≠0) :
    Design (Z →₂[μ] ℝ) := by
  let u : Z →₂[μ] ℝ := (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _
  have hu : ∀ᵐ z ∂μ,u z=1 := (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp
  have one (f : Z →₂[μ] ℝ) : ⟪f,u⟫ = ∫ z, f z ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    simp [hz]
  refine ⟨p,hp,u,B,S,?_,(one B).trans hb,(one S).trans hs,nb,ns⟩
  rw [one,integral_congr_ae hu]
  simp

/-- The literal population moment of the product of two arm pairs in a pure RCT. -/
def armProduct (p : ℝ) (f₀ f₁ v₀ v₁ : H) : ℝ := (1-p)*⟪f₀,v₀⟫+p*⟪f₁,v₁⟫

theorem armProductL2 {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (p : ℝ)
    (f₀ f₁ v₀ v₁ : Z →₂[μ] ℝ) :
    armProduct p f₀ f₁ v₀ v₁ =
    (1-p)*(∫ z,f₀ z*v₀ z ∂μ) + p*(∫ z,f₁ z*v₁ z ∂μ) := by
  simp [armProduct, MeasureTheory.L2.inner_def, real_inner_comm, mul_comm]

def armValue {Z : Type*} (v₀ v₁ : Z → ℝ) (w : Z × ArmObservation) :=
  if w.2.1=true then v₁ w.1 else v₀ w.1

/-- Integrating the observed regression residual against an arbitrary pair of
regressors gives the product moment of the two conditional-mean residuals.
Thus arbitrary outcome noise within either arm is allowed. -/
theorem observedNormalMoment {Z : Type*} [MeasurableSpace Z] (E : Experiment Z)
    {p : ℝ} (prob : 0<p ∧ p<1) (constant : ∀ z, E.p z=p)
    (hy : MemLp (Experiment.outcome (Z := Z)) 2 E.joint)
    (f₀ f₁ v₀ v₁ : Z → ℝ) (hf₀ : MemLp f₀ 2 E.μ) (hf₁ : MemLp f₁ 2 E.μ)
    (hv₀ : MemLp v₀ 2 E.μ) (hv₁ : MemLp v₁ 2 E.μ) :
    (∫ w,(Experiment.outcome w-armValue f₀ f₁ w)*armValue v₀ v₁ w ∂E.joint) =
    (1-p)*(∫ z,(E.mean₀ z-f₀ z)*v₀ z ∂E.μ)+p*(∫ z,(E.mean₁ z-f₁ z)*v₁ z ∂E.μ) := by
  classical
  let s := {w : Z × ArmObservation | w.2.1 = true}
  have hs : MeasurableSet s := (measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)
  have av (a b : Z → ℝ) (ha : MemLp a 2 E.μ) (hb : MemLp b 2 E.μ) :
      MemLp (armValue a b) 2 E.joint := by
    convert MemLp.piecewise hs ((E.liftLp hb).restrict _) ((E.liftLp ha).restrict _) using 1
  have hi := (hy.sub (av _ _ hf₀ hf₁)).integrable_mul (av _ _ hv₀ hv₁)
  change Integrable (fun w => (Experiment.outcome w-armValue f₀ f₁ w)*armValue v₀ v₁ w)
    (E.μ ⊗ₘ E.kernel) at hi
  have ⟨m0,m1,_⟩ := E.meanAndVarianceMoments hy (lt_min prob.1 (sub_pos.mpr prob.2))
    (fun z => by rw [constant]; exact ⟨min_le_left _ _,min_le_right _ _⟩)
  have i0 : Integrable (fun z => (1-p)*((E.mean₀ z-f₀ z)*v₀ z)) E.μ :=
    ((m0.sub hf₀).integrable_mul hv₀).const_mul _
  have i1 : Integrable (fun z => p*((E.mean₁ z-f₁ z)*v₁ z)) E.μ :=
    ((m1.sub hf₁).integrable_mul hv₁).const_mul _
  rw [Experiment.joint, Measure.integral_compProd hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i0 i1]
  apply integral_congr_ae
  have hh := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  filter_upwards [E.conditionalMoments hy, hh.1] with z hz hc
  rw [show E.kernel z = armMixture (E.p z) (E.K₀ z) (E.K₁ z) by rfl,
    integral_armMixture (E.overlap z).1.le (E.overlap z).2.le _ _ _ hc]
  have y0 : Integrable (fun y : ℝ => y) (E.K₀ z) := hz.1.integrable one_le_two
  have y1 : Integrable (fun y : ℝ => y) (E.K₁ z) := hz.2.integrable one_le_two
  simp only [Experiment.outcome,armValue,Bool.false_eq_true,if_false,if_true,constant, integral_mul_const,
    integral_sub y0 (integrable_const _),
    integral_sub y1 (integrable_const _)]
  simp [Experiment.mean₀,Experiment.mean₁,meanY,add_comm]

namespace Design
variable (D : Design H)

/-- We test the two arm residuals against 1, B, D and DS, in that order.
The intercept absorbs the centering of the baseline proxy. -/
def NormalEquations (b t : H) (a c β s : ℝ) : Prop :=
  let r₀ := b-a • D.one-c • D.B
  let r₁ := b+t-(a+β) • D.one-c • D.B-s • D.S
  armProduct D.p r₀ r₁ D.one D.one = 0 ∧
  armProduct D.p r₀ r₁ D.B D.B = 0 ∧
  armProduct D.p r₀ r₁ 0 D.one = 0 ∧
  armProduct D.p r₀ r₁ 0 D.S = 0

def gamma := ⟪D.B,D.S⟫/⟪D.B,D.B⟫
def denominator := ⟪D.S,D.S⟫ - D.p*D.gamma*⟪D.B,D.S⟫

theorem gammaCoefficient : D.gamma*⟪D.B,D.B⟫ = ⟪D.B,D.S⟫ :=
  div_mul_cancel₀ _ (real_inner_self_pos.mpr D.variesB).ne'

theorem positiveDenominator : 0 < D.denominator := by
  have sg : 0 ≤ ⟪D.S-D.gamma • D.B, D.S-D.gamma • D.B⟫ := real_inner_self_nonneg
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm D.B D.S] at sg
  rw [D.gammaCoefficient] at sg
  have rem : 0 ≤ ⟪D.S,D.S⟫-D.gamma*⟪D.B,D.S⟫ := by
    linarith
  have hs := real_inner_self_pos.mpr D.variesS
  have h := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr D.interior.2) hs)
    (mul_nonneg D.interior.1.le rem)
  dsimp [denominator]; linarith

/-- Solving the actual four normal equations gives the average treatment
effect as the coefficient of D. The DS slope can include baseline association.
The residualized interaction has variance p times the displayed denominator. -/
theorem projection (b t : H) (a c β s : ℝ) (fit : D.NormalEquations b t a c β s) :
    β = ⟪t,D.one⟫ ∧
    s = (⟪b,D.S⟫+⟪t,D.S⟫-D.gamma*(⟪b,D.B⟫+D.p*⟪t,D.B⟫))/D.denominator := by
  rcases fit with ⟨h0,hB,hD,hS⟩
  have oneB : ⟪D.one,D.B⟫ = 0 := (real_inner_comm _ _).trans D.centeredB
  have oneS : ⟪D.one,D.S⟫ = 0 := (real_inner_comm _ _).trans D.centeredS
  simp only [armProduct,inner_sub_left,inner_add_left,real_inner_smul_left,inner_zero_right,
    D.centeredB,D.centeredS,D.normalized,oneB,oneS,real_inner_comm D.B D.S,mul_zero,
    mul_one,sub_zero,zero_add,mul_eq_zero,D.interior.1.ne',false_or] at h0 hB hD hS
  have c0 : ⟪b,D.one⟫-a = 0 := by
    apply (mul_eq_zero.mp (show (1-D.p)*(⟪b,D.one⟫-a)=0 by rw [hD,mul_zero,add_zero] at h0; exact h0)).resolve_left
    exact (sub_pos.mpr D.interior.2).ne'
  constructor
  · linarith
  · apply (eq_div_iff D.positiveDenominator.ne').2
    have nB : c*⟪D.B,D.B⟫+D.p*s*⟪D.B,D.S⟫ = ⟪b,D.B⟫+D.p*⟪t,D.B⟫ := by
      linear_combination -hB
    have nS : s*⟪D.S,D.S⟫ + c*⟪D.B,D.S⟫ = ⟪b,D.S⟫ + ⟪t,D.S⟫ := by linarith
    unfold denominator
    linear_combination nS - D.gamma*nB + c*D.gammaCoefficient

/-- If the centered S belongs to the span of the centered B, the slope
equals the CATE BLP slope for every pair of outcome regressions. -/
theorem spanningProxies (b t : H) (a c β s k : ℝ) (spans : D.S = k • D.B)
    (fit : D.NormalEquations b t a c β s) : s = ⟪t,D.S⟫/⟪D.S,D.S⟫ := by
  have h := (D.projection b t a c β s fit).2
  have hk : D.gamma = k := by
    unfold gamma
    rw [spans,real_inner_smul_right]
    exact mul_div_cancel_right₀ _ (real_inner_self_pos.mpr D.variesB).ne'
  have num : ⟪b,D.S⟫+⟪t,D.S⟫-D.gamma*(⟪b,D.B⟫+D.p*⟪t,D.B⟫) =
      (1-D.p)*⟪t,D.S⟫ := by rw [hk,spans]; simp only [real_inner_smul_right]; ring
  have den : D.denominator = (1-D.p)*⟪D.S,D.S⟫ := by
    rw [denominator,hk,spans]
    simp only [real_inner_smul_right,real_inner_smul_left]
    ring
  rw [h,num,den]
  exact mul_div_mul_left _ _ (sub_pos.mpr D.interior.2).ne'

/-- When both conditional outcome components are orthogonal to the two
proxies, the classical slope and the CATE slope both vanish. -/
theorem uncorrelatedOutcomes (b t : H) (a c β s : ℝ)
    (bb : ⟪b,D.B⟫=0) (bs : ⟪b,D.S⟫=0) (tb : ⟪t,D.B⟫=0) (ts : ⟪t,D.S⟫=0)
    (fit : D.NormalEquations b t a c β s) : s = 0 ∧ ⟪t,D.S⟫/⟪D.S,D.S⟫=0 := by
  have h := (D.projection b t a c β s fit).2
  simp [bb,bs,tb,ts] at h ⊢
  exact h

/-- For orthogonal proxies the excess over the CATE slope equals the
projection slope of the control-arm mean on S. -/
theorem uncorrelatedProxies (b t : H) (a c β s : ℝ) (bs : ⟪D.B,D.S⟫=0)
    (fit : D.NormalEquations b t a c β s) :
    s = ⟪t,D.S⟫/⟪D.S,D.S⟫ + ⟪b,D.S⟫/⟪D.S,D.S⟫ := by
  rw [(D.projection b t a c β s fit).2]
  simp [denominator,gamma,bs,add_div,add_comm]

/-- R is the residual of DS after projecting on the other three regressors.
Its two arm values give the Frisch–Waugh–Lovell formula in the appendix. -/
theorem residualizedInteraction (b t : H) (a c β s : ℝ) (fit : D.NormalEquations b t a c β s) :
    let R₀ := -(D.p*D.gamma) • D.B
    let R₁ := D.S-(D.p*D.gamma) • D.B
    armProduct D.p R₀ R₁ D.one D.one = 0 ∧ armProduct D.p R₀ R₁ D.B D.B = 0 ∧
    armProduct D.p R₀ R₁ 0 D.one = 0 ∧
    armProduct D.p R₀ R₁ R₀ R₁ = D.p*D.denominator ∧
    s = armProduct D.p b (b+t) R₀ R₁ / armProduct D.p R₀ R₁ R₀ R₁ := by
  dsimp only
  have co := D.gammaCoefficient
  have orthB : armProduct D.p (-(D.p*D.gamma) • D.B) (D.S-(D.p*D.gamma) • D.B) D.B D.B = 0 := by
    simp only [armProduct,inner_sub_left,real_inner_smul_left,real_inner_comm D.B D.S]
    linear_combination -D.p*co
  have var : armProduct D.p (-(D.p*D.gamma) • D.B) (D.S-(D.p*D.gamma) • D.B)
      (-(D.p*D.gamma) • D.B) (D.S-(D.p*D.gamma) • D.B) = D.p*D.denominator := by
    simp only [armProduct,denominator,inner_sub_left,inner_sub_right,
      real_inner_smul_left, real_inner_smul_right,real_inner_comm D.B D.S]
    linear_combination (D.p^2*D.gamma)*co
  have num : armProduct D.p b (b+t) (-(D.p*D.gamma) • D.B) (D.S-(D.p*D.gamma) • D.B) =
      D.p*(⟪b,D.S⟫+⟪t,D.S⟫-D.gamma*(⟪b,D.B⟫+D.p*⟪t,D.B⟫)) := by
    simp only [armProduct,inner_sub_right,real_inner_smul_right,inner_add_left]; ring
  refine ⟨?_,orthB,?_,var,?_⟩
  · simp [armProduct,inner_sub_left,real_inner_smul_left,D.centeredB,D.centeredS]
  · simp [armProduct,inner_sub_left,real_inner_smul_left,D.centeredB,D.centeredS]
  · rw [num,var,(D.projection b t a c β s fit).2,mul_div_mul_left _ _ D.interior.1.ne']

end Design

def sign (b : Bool) : ℝ := if b then 1 else -1
def treat (b : Bool) : ℝ := if b then 1 else 0
def fair (f : Bool → ℝ) := (f false+f true)/2
def expectation (f : Bool → Bool → Bool → ℝ) := fair fun b => fair fun s => fair (f b s)
def feature (j : Fin 4) (b s d : Bool) : ℝ :=
  ![1,sign b,treat d,treat d*sign s] j

/-- Take independent fair signs B and S and randomize D independently. With
Y(0)=Y(1)=S, the CATE is identically zero. The observed four OLS moments
uniquely determine the interaction coefficient, and its value is one. -/
theorem counterexample (a c β u : ℝ) :
    (∀ j, expectation (fun b s d =>
      (sign s-a-c*sign b-β*treat d-u*treat d*sign s)*feature j b s d) = 0) ↔
    a=0 ∧ c=0 ∧ β=0 ∧ u=1 := by
  norm_num [Fin.forall_fin_succ,expectation,fair,sign,treat,feature]
  constructor
  · rintro ⟨h0,hB,hD,hS⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num
/-- In the same trial, compare both projection problems. The outcome
interaction slope is one and the CATE BLP slope is zero. -/
theorem counterexampleSlopes (a c β u A U : ℝ)
    (fit : ∀ j, expectation (fun b s d =>
      (sign s-a-c*sign b-β*treat d-u*treat d*sign s)*feature j b s d) = 0)
    (meanEq : expectation (fun _ s _ => (sign s-sign s)-A-U*sign s)=0)
    (slopeEq : expectation (fun _ s _ => ((sign s-sign s)-A-U*sign s)*sign s)=0) :
    β=A ∧ u=1 ∧ U=0 ∧ u≠U := by
  have ⟨_,_,hβ,hu⟩ := (counterexample _ _ _ _).1 fit
  norm_num [expectation,fair,sign] at meanEq slopeEq
  exact ⟨by linarith,hu,by linarith,by linarith⟩

end
end GenericML.ClassicalOLS
