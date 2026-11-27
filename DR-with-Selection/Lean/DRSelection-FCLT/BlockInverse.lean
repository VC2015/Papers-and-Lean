import Init

namespace DRSelection

/-!
Equation (E.27) as an identity of linear operators. The types `P` and
`Q` may differ. In the finite-dimensional application these are the
parameter spaces for the first and second estimation steps. The map
`cross : P → Q` represents the possibly rectangular block J₂₁.
The argument only uses the additive structure on Q.
-/

namespace BlockInverse

universe u v

/-- The additive laws used below, stated explicitly to keep the proof
independent of any matrix or analysis library. -/
structure AdditiveLaws (Q : Type v) [Add Q] [Neg Q] [Zero Q] : Prop where
  assoc : ∀ a b c : Q, (a + b) + c = a + (b + c)
  comm : ∀ a b : Q, a + b = b + a
  zero_add : ∀ a : Q, 0 + a = a
  neg_add : ∀ a : Q, -a + a = 0

/-- Action of the lower-triangular Jacobian on a parameter increment. -/
def applyJacobian {P : Type u} {Q : Type v} [Add Q]
    (h₁ : P → P) (cross : P → Q) (h₂ : Q → Q) (x : P × Q) : P × Q :=
  (h₁ x.1, cross x.1 + h₂ x.2)

/-- Action of the proposed inverse on a stacked score. Its lower-left
block is −H₂⁻¹ J₂₁ H₁⁻¹, with composition from right to left. -/
def applyInverse {P : Type u} {Q : Type v} [Add Q] [Neg Q]
    (k₁ : P → P) (cross : P → Q) (k₂ : Q → Q) (s : P × Q) : P × Q :=
  (k₁ s.1, -k₂ (cross (k₁ s.1)) + k₂ s.2)

/-- The displayed inverse works in both orders. Here k₁ and k₂ are the
two-sided inverses of h₁ and h₂. A linear h₂ and its linear inverse
automatically satisfy the three displayed additivity/negation laws. -/
theorem twoSidedInverse
    {P : Type u} {Q : Type v} [Add Q] [Neg Q] [Zero Q]
    (laws : AdditiveLaws Q)
    (h₁ k₁ : P → P) (h₂ k₂ : Q → Q) (cross : P → Q)
    (left₁ : ∀ x, k₁ (h₁ x) = x) (right₁ : ∀ x, h₁ (k₁ x) = x)
    (left₂ : ∀ y, k₂ (h₂ y) = y) (right₂ : ∀ y, h₂ (k₂ y) = y)
    (mapAdd : ∀ x y, h₂ (x + y) = h₂ x + h₂ y)
    (mapNeg : ∀ x, h₂ (-x) = -h₂ x)
    (invAdd : ∀ x y, k₂ (x + y) = k₂ x + k₂ y) :
    (∀ x, applyInverse k₁ cross k₂ (applyJacobian h₁ cross h₂ x) = x) ∧
    (∀ s, applyJacobian h₁ cross h₂ (applyInverse k₁ cross k₂ s) = s) := by
  constructor
  · intro x
    rcases x with ⟨a, b⟩
    simp only [applyInverse, applyJacobian, left₁, invAdd, left₂]
    rw [← laws.assoc, laws.neg_add, laws.zero_add]
  · intro s
    rcases s with ⟨a, b⟩
    simp only [applyInverse, applyJacobian, right₁, mapAdd, mapNeg, right₂]
    rw [← laws.assoc, laws.comm (cross (k₁ a)) (-(cross (k₁ a))),
        laws.neg_add, laws.zero_add]

end BlockInverse

end DRSelection
