import DiscreteInstrumentRank
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! On a convex parameter set the segment joining two candidates stays
inside the model. A strictly positive quadratic form for the projected
Jacobian on the entire set makes the projected moments strictly
monotone along every such segment. -/

open Set
open scoped Matrix
noncomputable section
namespace DRSelection.DiscreteInstruments

private noncomputable def dotFunctional {n : ℕ} (h : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dotProduct h
      map_add' := dotProduct_add h
      map_smul' := fun a z => dotProduct_smul a h z }

private theorem jacobian_apply {d k : ℕ} (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ)
    (p h : Fin (d+1) → ℝ) :
    (jacobian v ρ p).mulVec h = fderiv ℝ (moments v ρ) p h := by
  rw [jacobian,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rfl

/-- Positive quasi-definiteness of the projected moment Jacobian at all
points of a convex domain implies strict monotonicity for finite changes
in the parameter. Symmetry of the Jacobian is unnecessary. -/
theorem strict_monotonicity_of_positive_quadratic {d k : ℕ}
    (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ) (P : Set (Fin (d+1) → ℝ))
    (conv : Convex ℝ P) (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (positive : ∀ p ∈ P, ∀ h : Fin (d+1) → ℝ, h ≠ 0 →
      0 < dotProduct h ((B * jacobian v ρ p).mulVec h))
    {p q : Fin (d+1) → ℝ} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) :
    0 < dotProduct (q-p) (B.mulVec (moments v ρ q) - B.mulVec (moments v ρ p)) := by
  let h := q-p
  have hn : h ≠ 0 := sub_ne_zero.mpr ne.symm
  let γ := fun t : ℝ => p + t • h
  let H := dotFunctional h
  let proj := B.mulVecLin.toContinuousLinearMap
  let g := fun t : ℝ => H (proj (moments v ρ (γ t)))
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt g (dotProduct h ((B * jacobian v ρ (γ t)).mulVec h)) t := by
    have htP : γ t ∈ P := conv.add_smul_sub_mem hp hq ht
    have diff : DifferentiableAt ℝ (moments v ρ) (γ t) := by
      by_contra! bad
      have eq := fderiv_zero_of_not_differentiableAt bad
      have pos := positive _ htP h hn
      rw [← Matrix.mulVec_mulVec,jacobian_apply,eq] at pos
      simp at pos
    have line : HasDerivAt γ h t := by simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add p
    have hd := H.hasFDerivAt.comp_hasDerivAt t (proj.hasFDerivAt.comp_hasDerivAt t
      (diff.hasFDerivAt.comp_hasDerivAt t line))
    rw [← Matrix.mulVec_mulVec,jacobian_apply]
    exact hd
  have mono : StrictMonoOn g (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      have mem := interior_subset ht
      rw [(hd t mem).deriv]
      exact positive _ (conv.add_smul_sub_mem hp hq mem) h hn
  have lt : g 0 < g 1 := mono ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have γ1 : γ 1 = q := by dsimp [γ,h]; rw [one_smul]; abel
  have γ0 : γ 0 = p := by simp [γ]
  change dotProduct h (B.mulVec (moments v ρ (γ 0))) < dotProduct h (B.mulVec (moments v ρ (γ 1))) at lt
  rw [γ0,γ1] at lt
  rw [dotProduct_sub]
  exact sub_pos.mpr lt

/-- Global identification under positive quasi-definiteness throughout
the convex parameter domain. -/
theorem identification_of_positive_quadratic {d k : ℕ}
    (v : Fin k → ℝ) (ρ : Fin k → (Fin d → ℝ) → ℝ) (P : Set (Fin (d+1) → ℝ))
    (conv : Convex ℝ P) (B : Matrix (Fin (d+1)) (Fin k) ℝ)
    (positive : ∀ p ∈ P, ∀ h : Fin (d+1) → ℝ, h ≠ 0 →
      0 < dotProduct h ((B * jacobian v ρ p).mulVec h))
    (p₀ : Fin (d+1) → ℝ) (hp₀ : p₀ ∈ P) (R : Fin k → ℝ) (truth : moments v ρ p₀ = R) :
    ∀ p ∈ P, moments v ρ p = R ↔ p = p₀ := by
  apply identification_of_projected_injOn v ρ P B _ p₀ hp₀ R truth
  intro p hp q hq eq
  by_contra ne
  have pos := strict_monotonicity_of_positive_quadratic v ρ P conv B positive hp hq ne
  change B.mulVec (moments v ρ p) = B.mulVec (moments v ρ q) at eq
  rw [eq,sub_self,dotProduct_zero] at pos
  exact lt_irrefl _ pos

end DRSelection.DiscreteInstruments
