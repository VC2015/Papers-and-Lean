import GenericML.Oracle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity

/-! Offset Rademacher averages for convex least squares. The index type can be
uncountable: the only boundedness needed for a pointwise supremum is a
uniform bound over the index. A sign average is represented by its elementary
two-point recursion, with an arbitrary offset that depends on the index. -/
namespace GenericML.Learning
open MeasureTheory Set

noncomputable section

/-- A bounded real family on the regression class. -/
structure Family (F : Type*) where
  val : F → ℝ
  bounded : ∃ C : ℝ, ∀ f, |val f| ≤ C

namespace Family
variable {F : Type*}
instance : CoeFun (Family F) (fun _ => F → ℝ) := ⟨val⟩
@[ext] theorem ext {a b : Family F} (h : ∀ f, a f = b f) : a=b := by
  cases a; cases b; congr; exact funext h
instance : Zero (Family F) := ⟨⟨fun _ => 0, ⟨0,fun _ => by simp⟩⟩⟩
instance : Add (Family F) := ⟨fun a b => ⟨fun f => a f+b f, by
  obtain ⟨A,hA⟩ := a.bounded; obtain ⟨B,hB⟩ := b.bounded
  exact ⟨A+B, fun f => (abs_add_le _ _).trans (add_le_add (hA f) (hB f))⟩⟩⟩
instance : Neg (Family F) := ⟨fun a => ⟨fun f => -a f, by simpa only [abs_neg] using a.bounded⟩⟩
instance : Sub (Family F) := ⟨fun a b => a + -b⟩
instance : SMul ℝ (Family F) := ⟨fun c a => ⟨fun f => c*a f, by
  obtain ⟨A,hA⟩ := a.bounded
  exact ⟨|c| * A, fun f => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA f) (abs_nonneg _)⟩⟩⟩
@[simp] theorem zero_apply (f:F) : (0:Family F) f = 0 := rfl
@[simp] theorem add_apply (a b:Family F) (f:F) : (a+b) f = a f+b f := rfl
@[simp] theorem neg_apply (a:Family F) (f:F) : (-a) f = -a f := rfl
@[simp] theorem sub_apply (a b:Family F) (f:F) : (a-b) f = a f-b f := rfl
@[simp] theorem smul_apply (c:ℝ) (a:Family F) (f:F) : (c • a) f = c*a f := rfl

def sup (a:Family F) : ℝ := ⨆ f, a f
theorem le_sup (a:Family F) (f:F) : a f ≤ a.sup := by
  apply le_ciSup _ f
  obtain ⟨C,h⟩ := a.bounded
  exact ⟨C,by rintro _ ⟨k,rfl⟩; exact (le_abs_self _).trans (h k)⟩
theorem sup_le [Nonempty F] (a:Family F) {C:ℝ} (h:∀ f,a f ≤ C) : a.sup ≤ C :=
  ciSup_le h

/-- One-coordinate contraction with an arbitrary fixed offset. Two independent
choices of index witness the two suprema on the left. Their order determines
which sign to use on the right. -/
theorem pairContract [Nonempty F] (v a b:Family F)
    (h : ∀ f g, |a f-a g| ≤ |b f-b g|) :
    (v+a).sup+(v-a).sup ≤ (v+b).sup+(v-b).sup := by
  apply (le_sub_iff_add_le).mp
  apply sup_le
  intro f
  apply (le_sub_iff_add_le).mpr
  apply (le_sub_iff_add_le').mp
  apply sup_le
  intro g
  have step := (le_abs_self (a f-a g)).trans (h f g)
  by_cases hfg : b g ≤ b f
  · rw [abs_of_nonneg (sub_nonneg.mpr hfg)] at step
    have p := (v+b).le_sup f
    have q := (v-b).le_sup g
    simp only [add_apply, sub_apply] at *
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hfg))] at step
    have p := (v+b).le_sup g
    have q := (v-b).le_sup f
    simp only [add_apply, sub_apply] at *
    linarith

end Family

variable {F : Type*} [Nonempty F]

/-- Expectation over independent symmetric signs of the supremum of an
offset plus a signed sum. Division by the sample size is done outside. -/
def signAverage (offset : Family F) : List (Family F) → ℝ
  | [] => offset.sup
  | t :: ts => (signAverage (offset + t) ts + signAverage (offset - t) ts)/2

private theorem contractHead (offset a b : Family F) (terms : List (Family F))
    (h : ∀ f g, |a f-a g| ≤ |b f-b g|) :
    signAverage (offset+a) terms + signAverage (offset-a) terms ≤
    signAverage (offset+b) terms + signAverage (offset-b) terms := by
  induction terms generalizing offset with
  | nil => exact Family.pairContract offset a b h
  | cons x xs ih =>
    have slide (v z : Family F) : (v+z)+x = (v+x)+z := by ext; simp; ring
    have slide' (v z : Family F) : (v+z)-x = (v-x)+z := by ext; simp; ring
    have move (v z : Family F) : (v-z)+x = (v+x)-z := by ext; simp; ring
    have move' (v z : Family F) : (v-z)-x = (v-x)-z := by ext; simp; ring
    simp only [signAverage, slide offset, slide' offset, move offset, move' offset]
    linarith [ih (offset+x), ih (offset-x)]

/-- Offset contraction for a bounded indexed class of any cardinality. -/
theorem offsetContraction (offset : Family F) (pairs : List (Family F × Family F))
    (lip : ∀ p ∈ pairs, ∀ f g, |p.1 f-p.1 g| ≤ |p.2 f-p.2 g|) :
    signAverage offset (pairs.map Prod.fst) ≤ signAverage offset (pairs.map Prod.snd) := by
  induction pairs generalizing offset with
  | nil => exact le_refl _
  | cons p ps ih =>
    have rest := fun q (hq:q ∈ ps) => lip q (List.mem_cons_of_mem _ hq)
    have h := contractHead offset p.1 p.2 (ps.map Prod.snd) (lip p (by simp))
    simp only [List.map_cons, signAverage]
    linarith [ih (offset+p.1) rest, ih (offset-p.1) rest]

/-- Projection along the segment between a squared-loss minimizer and any
competitor gives the variational inequality, even under misspecification. -/
theorem projectionGap (risk distance linear : ℝ) (hd : 0 ≤ distance)
    (identity : risk = distance+2*linear)
    (optimal : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ t^2*distance+2*t*linear) :
    distance ≤ risk := by
  by_contra! h
  have hl : linear < 0 := by linarith
  let t := min 1 (-linear/(distance+1))
  have ht : 0<t := lt_min zero_lt_one (div_pos (neg_pos.mpr hl) (by linarith))
  have ht' : t≤1 := min_le_left _ _
  have hb : t*(distance+1) ≤ -linear :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  nlinarith [optimal t ht.le ht', mul_neg_of_pos_of_neg ht hl,
    mul_le_mul_of_nonneg_left hb ht.le]

/-- Deterministic excess-risk inequality before introducing the ghost sample.
Both the training and population negative quadratic terms are retained. -/
theorem ghostBasicInequality {pop train qpop qtrain : ℝ}
    (qpos : 0 ≤ qtrain) (populationProjection : qpop ≤ pop) (empiricalProjection : qtrain ≤ -train) :
    pop ≤ (2*pop-qpop) - (2*train+qtrain) := by linarith

/-- The Lipschitz constant used in the contraction step for twice the centered
squared loss. The response and all predictors are bounded by M. -/
theorem squareLossContraction {pred pred' best y M : ℝ}
    (hf : |pred|≤M) (hg : |pred'|≤M) (hy : |y|≤M) :
    |2*((pred-y)^2-(best-y)^2) - 2*((pred'-y)^2-(best-y)^2)| ≤
      |(8*M)*pred-(8*M)*pred'| := by
  have hM : 0 ≤ M := (abs_nonneg pred).trans hf
  have eqn : 2*((pred-y)^2-(best-y)^2)-2*((pred'-y)^2-(best-y)^2) =
      2*(pred+pred'-2*y)*(pred-pred') := by ring
  have hb : |pred+pred'-2*y| ≤ 4*M := by
    rw [abs_le] at hf hg hy ⊢
    constructor <;> linarith
  rw [eqn, ← mul_sub, abs_mul, abs_mul, abs_mul]
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hM)]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (pred-pred'))]

end
end GenericML.Learning
