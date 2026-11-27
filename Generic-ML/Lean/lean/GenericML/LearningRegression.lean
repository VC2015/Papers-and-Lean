import GenericML.Learning

/-! Ordinary bounded, convex square-loss regression. The parameter need not be
a vector: only the realized prediction class must contain its line segments. -/
open MeasureTheory Finset
namespace GenericML.Learning
noncomputable section

structure Regression (X F : Type*) [MeasurableSpace X] where
  pred : X → F → ℝ
  y : X → ℝ
  M : ℝ
  measPred : ∀ f, Measurable (fun x => pred x f)
  measY : Measurable y
  boundPred : ∀ x f, |pred x f| ≤ M
  boundY : ∀ x, |y x| ≤ M
  segment : ∀ f g (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ h, ∀ x,
    pred x h = pred x f + t*(pred x g-pred x f)

namespace Regression
variable {X F : Type*} [MeasurableSpace X] (r : Regression X F)

def loss (x : X) (f : F) : ℝ := (r.pred x f - r.y x)^2

def risk (μ : Measure X) (f : F) : ℝ := ∫ x, r.loss x f ∂μ
def gap (μ : Measure X) (star f : F) : ℝ := r.risk μ f - r.risk μ star

private theorem diffBound {u v M : ℝ} (hu : |u|≤M) (hv : |v|≤M) : |u-v|≤2*M := by
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith

private theorem sqBound {u v M : ℝ} (hu : |u|≤M) (hv : |v|≤M) : (u-v)^2 ≤ (2*M)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (diffBound hu hv) 2

theorem lossBound (x : X) (f : F) : r.loss x f ≤ (2*r.M)^2 :=
  sqBound (r.boundPred x f) (r.boundY x)

/-- Twice excess loss at one observation. -/
def a (star : F) (x : X) : Family F :=
  ⟨fun f => 2*(r.loss x f-r.loss x star), ⟨2*(2*r.M)^2,fun f => by
    have hf := r.lossBound x f
    have hs := r.lossBound x star
    have pf : 0 ≤ r.loss x f := sq_nonneg _
    have ps : 0 ≤ r.loss x star := sq_nonneg _
    change |2*(r.loss x f-r.loss x star)| ≤ 2*(2*r.M)^2
    rw [abs_le]; constructor <;> linarith⟩⟩

/-- Negative offset uses the squared prediction distance from the oracle. -/
def q (star : F) (x : X) : Family F :=
  ⟨fun f => (r.pred x f-r.pred x star)^2, ⟨(2*r.M)^2,fun f => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sqBound (r.boundPred x f) (r.boundPred x star)⟩⟩

/-- Linear sign process after contraction. Centering at the oracle preserves
differences between any two indices. -/
def lin (star : F) (x : X) : Family F :=
  ⟨fun f => (8*r.M)*(r.pred x f-r.pred x star), ⟨|8*r.M| *(2*r.M),fun f => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (diffBound (r.boundPred x f) (r.boundPred x star)) (abs_nonneg _)⟩⟩

@[simp] theorem a_apply (star : F) (x : X) (f : F) :
    r.a star x f = 2*(r.loss x f-r.loss x star) := rfl
@[simp] theorem q_apply (star : F) (x : X) (f : F) :
    r.q star x f = (r.pred x f-r.pred x star)^2 := rfl
@[simp] theorem lin_apply (star : F) (x : X) (f : F) :
    r.lin star x f = (8*r.M)*(r.pred x f-r.pred x star) := rfl

theorem contraction (star f g : F) (x : X) :
    |r.a star x f-r.a star x g| ≤ |r.lin star x f-r.lin star x g| := by
  simp only [a_apply,lin_apply,loss]
  have h := squareLossContraction (best:=r.pred x star) (r.boundPred x f) (r.boundPred x g) (r.boundY x)
  convert h using 2; ring

theorem measurableLoss (f : F) : Measurable (fun x => r.loss x f) :=
  ((r.measPred f).sub r.measY).pow_const 2

theorem measurableQ (star f : F) : Measurable (fun x => r.q star x f) :=
  ((r.measPred f).sub (r.measPred star)).pow_const 2

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem integrableLoss (f : F) : Integrable (fun x => r.loss x f) μ :=
  (integrable_const ((2*r.M)^2)).mono' (r.measurableLoss f).aestronglyMeasurable
    (.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact r.lossBound x f))

theorem integrableQ (star f : F) : Integrable (fun x => r.q star x f) μ :=
  (integrable_const ((2*r.M)^2)).mono' (r.measurableQ star f).aestronglyMeasurable
    (.of_forall (fun x => by
      rw [q_apply, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact sqBound (r.boundPred x f) (r.boundPred x star)))

theorem integrableA (star f : F) : Integrable (fun x => r.a star x f) μ :=
  ((r.integrableLoss μ f).sub (r.integrableLoss μ star)).const_mul 2

theorem integralA (star f : F) : (∫ x, r.a star x f ∂μ) = 2*r.gap μ star f := by
  simp only [a_apply,integral_const_mul,integral_sub (r.integrableLoss μ f) (r.integrableLoss μ star),gap,risk]

theorem projection (star f : F) (optimal : ∀ g, r.risk μ star ≤ r.risk μ g) :
    (∫ x, r.q star x f ∂μ) ≤ r.gap μ star f := by
  let c := fun x => (r.pred x star-r.y x)*(r.pred x f-r.pred x star)
  have ic : Integrable c μ := (integrable_const (2*r.M*(2*r.M))).mono'
    (((r.measPred star).sub r.measY).mul ((r.measPred f).sub (r.measPred star))).aestronglyMeasurable
    (.of_forall (fun x => by
      change ‖(r.pred x star-r.y x)*(r.pred x f-r.pred x star)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (diffBound (r.boundPred x star) (r.boundY x))
        (diffBound (r.boundPred x f) (r.boundPred x star)) (abs_nonneg _) (by linarith [abs_nonneg (r.y x), r.boundY x])))
  have expansion (t : ℝ) (h : F) (segmentAt : ∀ x, r.pred x h = r.pred x star+t*(r.pred x f-r.pred x star)) :
      r.gap μ star h = t^2*(∫ x,r.q star x f ∂μ) + 2*t*(∫ x,c x ∂μ) := by
    have e (x : X) : r.loss x h-r.loss x star = t^2*(r.q star x f) + 2*t*c x := by
      simp only [loss,q_apply,c,segmentAt]; ring
    unfold gap risk
    rw [← integral_sub (r.integrableLoss μ h) (r.integrableLoss μ star)]
    simp only [e, integral_add ((r.integrableQ μ star f).const_mul _) (ic.const_mul _), integral_const_mul]
  apply projectionGap (r.gap μ star f) (∫ x,r.q star x f ∂μ) (∫ x,c x ∂μ) (integral_nonneg (fun x => sq_nonneg _))
  · simpa using expansion 1 f (fun x => by ring)
  · intro t t0 t1
    obtain ⟨h,hs⟩ := r.segment star f t t0 t1
    rw [← expansion t h hs]
    exact sub_nonneg.mpr (optimal h)

/-- The identical result for an empirical minimizer follows by applying the
population projection to the sum of Dirac measures on the training sample. -/
theorem trainProjection {n : ℕ} (s : Fin n → X) (fit star : F)
    (optimal : ∀ g, (∑ i, r.loss (s i) fit) ≤ ∑ i, r.loss (s i) g) :
    (∑ i,r.q star (s i) fit) ≤ (∑ i,r.loss (s i) star)-(∑ i,r.loss (s i) fit) := by
  let ν := Measure.sum (fun i : Fin n => Measure.dirac (s i))
  have empirical (b : X → ℝ) (hb : Measurable b) : (∫ x,b x ∂ν) = ∑ i,b (s i) := by
    change (∫ x,b x ∂Measure.sum (fun i : Fin n => Measure.dirac (s i))) = _
    rw [Measure.sum_fintype, integral_finset_sum_measure (fun i _ => integrable_dirac' hb.stronglyMeasurable)]
    simp only [integral_dirac' _ _ hb.stronglyMeasurable]
  have er (g : F) : r.risk ν g = ∑ i,r.loss (s i) g := empirical _ (r.measurableLoss g)
  have p := r.projection ν fit star (fun g => by rw [er,er]; exact optimal g)
  rw [gap,er,er,empirical _ (r.measurableQ fit star)] at p
  have symm (x : X) : r.q star x fit = r.q fit x star := by simp only [q_apply]; ring
  simpa only [symm] using p

end Regression
end
end GenericML.Learning
