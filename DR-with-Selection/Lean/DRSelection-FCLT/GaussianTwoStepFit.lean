import TwoStepScoreRoots
import SegmentJacobian

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.StochasticZ DRSelection.Model
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d r q k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

/-- Each step maximizes its correctly specified population likelihood at the
true parameter. The set of admissible coefficients is compact and the true
coefficient curve lies in its interior. -/
structure IdentifiedMaximum {d : ℕ} (Q : Interval → Vec d → ℝ) (θ : Interval → Vec d)
    (K : Set (Vec d)) : Prop where
  compact : IsCompact K
  box : ∀ x ∈ K, InBox x
  interior : ∀ t, θ t ∈ _root_.interior K
  max : ∀ t x, x ∈ K → Q t x ≤ Q t (θ t)
  unique : ∀ t x, x ∈ K → Q t x = Q t (θ t) → x = θ t

noncomputable def populationEntry (P : Measure (Z × W)) (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (t : Interval) (z : Vec d) : ℝ := ∫ w, observedEntry A a s dirs reg D Y t z w ∂P

omit [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O] in
/-- The selection likelihood uses the same contribution in the two
selected outcome cells, so a single first-step optimization suffices. -/
theorem selection_criterion_independent_threshold (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → O → Z × W)
    (p : ℕ × O) (t s : Interval) :
    empiricalEntry A a .selection [] reg D Y X p t = empiricalEntry A a .selection [] reg D Y X p s := by
  classical
  funext θ
  apply congrArg (fun f => DRSelection.FCLT.BracketULLN.average X f p.1 p.2)
  funext w
  by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ t <;> by_cases hys : Y w.2 ≤ s <;>
    simp [observedEntry,DRSelection.ScoreIncrements.score,likelihoodEntry,parameterEntry,contribution,hd,hy,hys]

/-- The first-step probit and the plug-in outcome likelihood are fitted
on the same iid observations. Their compact sample maximizers are uniformly
consistent and solve the two empirical estimating equations at every threshold
with outer probability tending to one. -/
theorem gaussian_two_step_fit (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)
    (reg : Z → Vec k) (mreg : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (A₁ : Fin 3 → Fin k → Fin r → ℝ) (a₁ : Fin 3 → Fin k → ℝ)
    (A₂ : Fin 3 → Fin k → Fin (r+q) → ℝ) (a₂ : Fin 3 → Fin k → ℝ)
    (π : Vec r) (θ : Interval → Vec q) (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (id₁ : IdentifiedMaximum (populationEntry P A₁ a₁ .selection [] reg D Y) (fun _ => π) K₁)
    (id₂ : IdentifiedMaximum (fun t x => populationEntry P A₂ a₂ .outcome [] reg D Y t (Fin.append π x)) θ K₂)
    (πhat : ℕ × O → Vec r) (fit : ℕ × O → Interval → Vec q)
    (admissible : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      πhat p ∈ K₁ ∧ ∀ t, fit p t ∈ K₂)
    (opt₁ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      IsMaxOn (empiricalEntry A₁ a₁ .selection [] reg D Y X p ⟨0,by norm_num⟩) K₁ (πhat p))
    (opt₂ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      ∀ t, IsMaxOn (fun v => empiricalEntry A₂ a₂ .outcome [] reg D Y X p t (Fin.append (πhat p) v)) K₂ (fit p t)) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    Continuous θ ∧ TendstoUniformly (fun p t => Fin.append (πhat p) (fit p t)) (fun t => Fin.append π (θ t)) l ∧
      (∀ᶠ p in l, ∀ t, ∀ v : Vec r, empiricalEntry A₁ a₁ .selection [v] reg D Y X p t (πhat p) = 0) ∧
      (∀ᶠ p in l, ∀ t, ∀ v : Vec q, empiricalEntry A₂ a₂ .outcome [Fin.append (0 : Vec r) v]
        reg D Y X p t (Fin.append (πhat p) (fit p t)) = 0) := by
  let f₁ := fun i t z => likelihoodEntry A₁ a₁ .selection [] i (t,reg z)
  let f₂ := fun i t z => likelihoodEntry A₂ a₂ .outcome [] i (t,reg z)
  let η := fun _ : Interval => π
  let prior := fun (p : ℕ × O) (_ : Interval) => πhat p
  let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
  have allOpt : ∀ᶠ p in l, ∀ t, IsMaxOn (empiricalEntry A₁ a₁ .selection [] reg D Y X p t) K₁ (πhat p) := by
    filter_upwards [opt₁] with p hp t
    rw [selection_criterion_independent_threshold A₁ a₁ reg D Y X p t ⟨0,by norm_num⟩]
    exact hp
  have k₁ (t : Interval) : π ∈ K₁ := interior_subset (id₁.interior t)
  have k₂ (t : Interval) : θ t ∈ K₂ := interior_subset (id₂.interior t)
  have con₁ : TendstoUniformly prior η l := by
    apply cell_argmax_consistency μ P X D Y data f₁ (regular_likelihood_entries A₁ a₁ .selection [] reg mreg S hS supp)
      K₁ id₁.compact id₁.box η k₁ id₁.max id₁.unique prior (admissible.mono (fun _ h _ => h.1))
    intro ε he
    filter_upwards [allOpt] with p hp t
    exact lt_of_le_of_lt (sub_nonpos.mpr ((hp t) (k₁ t))) he
  have priorBox : ∀ᶠ p in l, ∀ t, InBox (prior p t) := admissible.mono (fun _ h _ => id₁.box _ h.1)
  have ⟨ct,con₂,stack⟩ := plugin_cell_argmax_consistency μ P X D Y data f₂
    (regular_likelihood_entries A₂ a₂ .outcome [] reg mreg S hS supp) η (fun t => id₁.box _ (k₁ t))
    continuous_const prior priorBox con₁ K₂ id₂.compact id₂.box θ k₂ id₂.max id₂.unique fit
    (admissible.mono (fun _ h => h.2)) (by
      intro ε he
      filter_upwards [opt₂] with p hp t
      exact lt_of_le_of_lt (sub_nonpos.mpr ((hp t) (k₂ t))) he)
  exact ⟨ct,stack,selection_score_roots A₁ a₁ reg D Y X K₁ η continuous_const id₁.interior prior con₁ allOpt,
    outcome_score_roots A₂ a₂ reg D Y X prior K₂ θ ct id₂.interior fit con₂ opt₂⟩

end DRSelection.Fit
