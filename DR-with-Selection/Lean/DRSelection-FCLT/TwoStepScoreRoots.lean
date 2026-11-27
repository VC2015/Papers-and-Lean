import TwoStepConsistency
import LikelihoodDifferentiation

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.StochasticZ DRSelection.Model DRSelection.FCLT.BracketULLN
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d r q k : ℕ} {O Z W : Type*}

noncomputable def empiricalEntry (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (X : ℕ → O → Z × W) (p : ℕ × O) (t : Interval) (θ : Vec d) :=
  average X (observedEntry A a s dirs reg D Y t θ) p.1 p.2

/-- Optimizing over a parameter block makes the empirical score vanish in
every direction of that block. The other block can be estimated on the same data. -/
theorem interior_block_score_zero (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → O → Z × W)
    (p : ℕ × O) (t : Interval) (K : Set (Vec r)) (x : Vec r) (hx : x ∈ interior K)
    (chart : Vec r → Vec d) (push : Vec r → Vec d)
    (aff : ∀ u : ℝ, ∀ v, chart (x+u • v) = chart x+u • push v)
    (maximizes : IsMaxOn (fun u => empiricalEntry A a s [] reg D Y X p t (chart u)) K x) (v : Vec r) :
    empiricalEntry A a s [push v] reg D Y X p t (chart x) = 0 := by
  let f := fun u => empiricalEntry A a s [] reg D Y X p t (chart u)
  let g := fun u : ℝ => x+u • v
  have localMax : IsLocalMax f x := maximizes.isLocalMax (mem_interior_iff_mem_nhds.mp hx)
  have line : IsLocalMax (f ∘ g) 0 := by
    apply IsLocalMax.comp_continuous
    · simpa only [g,zero_smul,add_zero] using localMax
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have H := sample_entry_derivative A a s [] reg D Y t (chart x) (push v) X p.1 p.2 0
  have der : HasDerivAt (f ∘ g) (empiricalEntry A a s [push v] reg D Y X p t (chart x)) 0 := by
    simpa only [f,g,Function.comp_def,empiricalEntry,aff,zero_smul,add_zero] using H
  exact line.hasDerivAt_eq_zero der

variable {l : Filter (ℕ × O)}

theorem selection_score_roots (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → O → Z × W)
    (K : Set (Vec d)) (θ : Interval → Vec d) (ct : Continuous θ) (inside : ∀ t, θ t ∈ interior K)
    (fit : ℕ × O → Interval → Vec d) (con : TendstoUniformly fit θ l)
    (opt : ∀ᶠ p in l, ∀ t, IsMaxOn (empiricalEntry A a .selection [] reg D Y X p t) K (fit p t)) :
    ∀ᶠ p in l, ∀ t, ∀ v : Vec d, empiricalEntry A a .selection [v] reg D Y X p t (fit p t) = 0 := by
  filter_upwards [uniform_range_eventually_open θ ct fit con _ isOpen_interior inside,opt] with p hp hm t v
  exact interior_block_score_zero A a .selection reg D Y X p t K (fit p t) (hp t) id id (by intros; rfl) (hm t) v

theorem outcome_score_roots (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → O → Z × W)
    (ηhat : ℕ × O → Interval → Vec r) (K : Set (Vec q)) (θ : Interval → Vec q)
    (ct : Continuous θ) (inside : ∀ t, θ t ∈ interior K)
    (fit : ℕ × O → Interval → Vec q) (con : TendstoUniformly fit θ l)
    (opt : ∀ᶠ p in l, ∀ t, IsMaxOn (fun x => empiricalEntry A a .outcome [] reg D Y X p t
      (Fin.append (ηhat p t) x)) K (fit p t)) :
    ∀ᶠ p in l, ∀ t, ∀ v : Vec q, empiricalEntry A a .outcome [Fin.append (0 : Vec r) v] reg D Y X p t
      (Fin.append (ηhat p t) (fit p t)) = 0 := by
  filter_upwards [uniform_range_eventually_open θ ct fit con _ isOpen_interior inside,opt] with p hp hm t v
  apply interior_block_score_zero A a .outcome reg D Y X p t K (fit p t) (hp t)
    (Fin.append (ηhat p t)) (Fin.append (0 : Vec r)) _ (hm t) v
  intro u h
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

end DRSelection.Fit
