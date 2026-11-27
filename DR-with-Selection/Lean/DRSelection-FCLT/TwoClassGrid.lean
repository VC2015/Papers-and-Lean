import JointGridLaw
import ProcessGrid
import GridOuter

/-! Two index classes need not carry the same semimetric or use the same
grids. Their disjoint union puts both processes in one supremum-norm space,
and its finite grid reads both from the same data row. -/
open MeasureTheory Set Filter
open DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass
abbrev PairPath (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] := (A ⊕ B) →ᵇ ℝ
noncomputable instance (priority := 1100) pairPathMeasurable (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] :
    MeasurableSpace (PairPath A B) := borel _
noncomputable instance pairPathBorel (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] :
    BorelSpace (PairPath A B) := ⟨rfl⟩

variable {A B : Type*} {k l : ℕ}
noncomputable def joinPoint (a : Fin k → A) (b : Fin l → B) : Fin (k+l) → A ⊕ B := Fin.addCases (Sum.inl ∘ a) (Sum.inr ∘ b)
noncomputable def joinAnchor (a : A → Fin k) (b : B → Fin l) : A ⊕ B → Fin (k+l) := Sum.elim (fun x => (a x).castAdd l) (fun y => (b y).natAdd k)
@[simp] theorem joinPoint_anchor_left (a : Fin k → A) (b : Fin l → B) (u : A → Fin k) (v : B → Fin l) (x : A) :
    joinPoint a b (joinAnchor u v (.inl x)) = .inl (a (u x)) := by simp [joinPoint,joinAnchor]
@[simp] theorem joinPoint_anchor_right (a : Fin k → A) (b : Fin l → B) (u : A → Fin k) (v : B → Fin l) (x : B) :
    joinPoint a b (joinAnchor u v (.inr x)) = .inr (b (v x)) := by simp [joinPoint,joinAnchor]

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]

/-- A strict reconstruction error occurs in at least one of the two blocks. -/
theorem error_iff (a : Fin k → A) (b : Fin l → B) (u : A → Fin k) (v : B → Fin l) (f : PairPath A B)
    {δ : ℝ} (hδ : 0≤δ) :
    δ < dist f (extendGrid (joinAnchor u v) (readGrid (joinPoint a b) f)) ↔
      (∃ x, δ < |f (.inl x) - f (.inl (a (u x)))|) ∨ (∃ y, δ < |f (.inr y) - f (.inr (b (v y)))|) := by
  rw [grid_error_exceeds_iff _ _ _ hδ]
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl t => exact Or.inl ⟨t,by simpa using hx⟩
    | inr t => exact Or.inr ⟨t,by simpa using hx⟩
  · rintro (⟨x,h⟩ | ⟨y,h⟩)
    · exact ⟨.inl x,by simpa using h⟩
    · exact ⟨.inr y,by simpa using h⟩

end DRSelection.TwoClass
