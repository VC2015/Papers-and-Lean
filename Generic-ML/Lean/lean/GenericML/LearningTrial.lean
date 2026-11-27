import GenericML.LearningRegression
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two randomized-trial regressions in Theorem 5.2. The design law is
specified through the first two outcome moments conditional on covariates and
treatment. Nothing about minimizers or about excess risk is assumed of it. -/
open MeasureTheory GenericML.Population
namespace GenericML.Learning.Causal
noncomputable section

variable {Z X B S : Type*} [MeasurableSpace Z] [MeasurableSpace X]

/-- Bounded convex prediction dictionary (as functions, with arbitrary indexing). -/
structure Dictionary (Z J : Type*) [MeasurableSpace Z] (K : ℝ) where
  val : Z → J → ℝ
  meas : ∀ j, Measurable (fun z => val z j)
  bound : ∀ z j, |val z j| ≤ K
  segment : ∀ j l (t:ℝ), 0≤t → t≤1 → ∃ h, ∀ z, val z h = val z j+t*(val z l-val z j)

def w (p : ℝ) := 1/(p*(1-p))
def dval : Bool → ℝ | true => 1 | false => 0

def scale (m : Method) (p : ℝ) (D : Bool) := match m with
  | .wr => Real.sqrt (w p)
  | .ht => w p * (dval D-p)

def signal (m : Method) (p : ℝ) (D : Bool) := match m with
  | .wr => Real.sqrt (w p)*(dval D-p)
  | .ht => 1

def phi (m : Method) (p : ℝ) (D : Bool) (b s : ℝ) := scale m p D*b+signal m p D*s

/-- Conditional expectation of an arbitrary quadratic polynomial of the outcome
with coefficients fixed by the covariates and the treatment arm. -/
def quadraticMean (p m0 m1 v0 v1 : ℝ) (a b c : Bool → ℝ) :=
  (1-p)*(a false + b false*m0 + c false*(m0^2+v0)) +
  p*(a true+b true*m1+c true*(m1^2+v1))

/-- Observed rows, covariate marginal, and the primitive conditional moments.
The polynomial identity is the tower rule applied to the conditional means
and variances in the two arms, for bounded measurable coefficients. -/
structure Trial (X Z : Type*) [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) (K : ℝ) where
  z : X → Z
  arm : X → Bool
  y : X → ℝ
  p : Z → ℝ
  m0 : Z → ℝ
  m1 : Z → ℝ
  v0 : Z → ℝ
  v1 : Z → ℝ
  mz : Measurable z
  md : Measurable arm
  my : Measurable y
  mp : Measurable p
  mm0 : Measurable m0
  mm1 : Measurable m1
  mv0 : Measurable v0
  mv1 : Measurable v1
  hK : 1≤K
  byBound : ∀ x, |y x|≤K
  overlap : ∀ z, 0<p z ∧ p z<1
  bw : ∀ z, w (p z)≤K
  bm0 : ∀ z, |m0 z|≤K
  bm1 : ∀ z, |m1 z|≤K
  bv0 : ∀ z, |v0 z|≤K^2
  bv1 : ∀ z, |v1 z|≤K^2
  moments : ∀ (a b c : Bool → Z → ℝ),
    (∀ d, Measurable (a d) ∧ Measurable (b d) ∧ Measurable (c d)) →
    (∃ L : ℝ, ∀ d z, |a d z| ≤ L ∧ |b d z| ≤ L ∧ |c d z| ≤ L) →
    (∫ x, a (arm x) (z x)+b (arm x) (z x)*(y x)+c (arm x) (z x)*(y x)^2 ∂μ) =
    ∫ z, quadraticMean (p z) (m0 z) (m1 z) (v0 z) (v1 z)
      (fun d => a d z) (fun d => b d z) (fun d => c d z) ∂ν

variable {μ : Measure X} {ν : Measure Z} {K : ℝ}
variable (T : Trial X Z μ ν K) (Db : Dictionary Z B K) (Ds : Dictionary Z S K)

theorem wm (p : Z → ℝ) (mp : Measurable p) : Measurable (fun z => w (p z)) :=
  measurable_const.div (mp.mul (measurable_const.sub mp))

theorem scaleMeas {A : Type*} [MeasurableSpace A] (m : Method) (p : A→ℝ) (d:A→Bool)
    (mp : Measurable p) (md : Measurable d) : Measurable (fun x => scale m (p x) (d x)) := by
  have mD : Measurable (dval ∘ d) := (Measurable.of_discrete (f:=dval)).comp md
  cases m with
  | wr => exact Real.continuous_sqrt.measurable.comp (wm p mp)
  | ht => exact (wm p mp).mul (mD.sub mp)

theorem signalMeas {A : Type*} [MeasurableSpace A] (m : Method) (p : A→ℝ) (d:A→Bool)
    (mp : Measurable p) (md : Measurable d) : Measurable (fun x => signal m (p x) (d x)) := by
  have mD : Measurable (dval ∘ d) := (Measurable.of_discrete (f:=dval)).comp md
  cases m with
  | wr => exact (Real.continuous_sqrt.measurable.comp (wm p mp)).mul (mD.sub mp)
  | ht => exact measurable_const

theorem factorBounds (m : Method) (z : Z) (d : Bool) :
    |scale m (T.p z) d|≤K ∧ |signal m (T.p z) d|≤K := by
  have hn := T.overlap z
  have h0 : 0≤K := zero_le_one.trans T.hK
  have hK2 : K ≤ K^2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr T.hK)]
  have ws : 0 ≤ w (T.p z) := by unfold w; exact one_div_nonneg.mpr (mul_nonneg hn.1.le (sub_nonneg.mpr hn.2.le))
  have sw : |Real.sqrt (w (T.p z))| ≤ K := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_iff.mpr ⟨h0,(T.bw z).trans hK2⟩
  have dd : |dval d-T.p z|≤1 := by cases d <;> simp only [dval] <;> apply abs_le.mpr <;> constructor <;> linarith
  have bound {a : ℝ} (ha : |a|≤K) : |a*(dval d-T.p z)|≤K := by
    rw [abs_mul]; simpa using mul_le_mul ha dd (abs_nonneg _) h0
  cases m with
  | wr => exact ⟨sw,bound sw⟩
  | ht => exact ⟨bound (by rw [abs_of_nonneg ws]; exact T.bw z),by simpa [signal] using T.hK⟩

theorem phiBound (m : Method) (z : Z) (d : Bool) (f : B×S) :
    |phi m (T.p z) d (Db.val z f.1) (Ds.val z f.2)| ≤ 2*K^2 := by
  obtain ⟨h,h'⟩ := factorBounds T m z d
  have hK := zero_le_one.trans T.hK
  have hb := mul_le_mul h (Db.bound z f.1) (abs_nonneg _) hK
  have hs := mul_le_mul h' (Ds.bound z f.2) (abs_nonneg _) hK
  unfold phi
  have triangle := abs_add_le (scale m (T.p z) d * Db.val z f.1) (signal m (T.p z) d * Ds.val z f.2)
  simp only [abs_mul] at triangle
  nlinarith

/-- A is ordinary least squares on the sqrt(w)-transformed response and
predictors. B uses the Horvitz–Thompson transformed response and baseline. -/
def regression (m : Method) : Regression X (B×S) where
  pred x f := phi m (T.p (T.z x)) (T.arm x) (Db.val (T.z x) f.1) (Ds.val (T.z x) f.2)
  y x := scale m (T.p (T.z x)) (T.arm x)*T.y x
  M := 2*K^2
  measPred f := ((scaleMeas m _ _ (T.mp.comp T.mz) T.md).mul ((Db.meas _).comp T.mz)).add
    ((signalMeas m _ _ (T.mp.comp T.mz) T.md).mul ((Ds.meas _).comp T.mz))
  measY := (scaleMeas m _ _ (T.mp.comp T.mz) T.md).mul T.my
  boundPred x f := phiBound T Db Ds m _ _ f
  boundY x := by
    rw [abs_mul]
    have h := mul_le_mul (factorBounds T m (T.z x) (T.arm x)).1 (T.byBound x) (abs_nonneg _) (zero_le_one.trans T.hK)
    nlinarith [sq_nonneg K]
  segment f g t ht ht' := by
    obtain ⟨b,hb⟩ := Db.segment f.1 g.1 t ht ht'
    obtain ⟨s,hs⟩ := Ds.segment f.2 g.2 t ht ht'
    exact ⟨(b,s),fun x => by simp only [phi,hb,hs]; ring⟩

theorem quadIdentity (m : Method) (p y0 y1 v0 v1 b s : ℝ) (hp : 0<p) (hq : p<1) :
    quadraticMean p y0 y1 v0 v1
      (fun d => (phi m p d b s)^2) (fun d => -2*phi m p d b s*scale m p d)
      (fun d => (scale m p d)^2) = armLoss m p y0 y1 v0 v1 b s := by
  have wp : 0≤w p := by unfold w; exact one_div_nonneg.mpr (mul_nonneg hp.le (sub_nonneg.mpr hq.le))
  have np : p ≠ 0 := hp.ne'
  have nq : 1-p ≠ 0 := (sub_pos.mpr hq).ne'
  have wr (d y v : ℝ) : ((Real.sqrt (w p)*b + Real.sqrt (w p)*d*s)^2 +
      (-2*(Real.sqrt (w p)*b + Real.sqrt (w p)*d*s)*Real.sqrt (w p))*y +
      (Real.sqrt (w p))^2*(y^2+v)) = w p*((y-b-d*s)^2+v) := by
    calc
      _ = (Real.sqrt (w p))^2*((y-b-d*s)^2+v) := by ring
      _ = _ := by rw [Real.sq_sqrt wp]
  have ht (h y v : ℝ) : (h*b+s)^2 + (-2*(h*b+s)*h)*y + h^2*(y^2+v) =
      (h*(y-b)-s)^2+h^2*v := by ring
  cases m with
  | wr =>
    simp only [quadraticMean,phi,scale,signal,dval,armLoss,wr]
    simp only [w]; ring
  | ht =>
    simp only [quadraticMean,phi,scale,signal,dval,armLoss,ht]
    have e0 : w p*(0-p) = -(1-p)⁻¹ := by unfold w; field_simp [np,nq]
    have e1 : w p*(1-p) = p⁻¹ := by unfold w; field_simp [np,nq]; ring
    rw [e0,e1]
    simp only [div_eq_inv_mul, ← inv_pow]
    ring


end
end GenericML.Learning.Causal
