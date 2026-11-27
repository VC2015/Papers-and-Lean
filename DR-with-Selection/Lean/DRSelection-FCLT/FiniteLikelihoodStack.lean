import FiniteDesignStack

open Filter MeasureTheory Set
open DRSelection.Fit DRSelection.Model
open scoped Topology
noncomputable section
namespace DRSelection.FiniteThreshold
variable {r q n k : ℕ} {Z W O : Type*}

/-- Choose the appropriate threshold index and local score coordinate for
each row of the finite likelihood system. Selection scores do not depend
on the arbitrary reference threshold. -/
noncomputable def locate (r q : ℕ) (ref : Fin n) : Fin (r+n*q) → Fin n × Fin (r+q) :=
  Fin.addCases (fun j => (ref,Fin.castAdd q j)) (fun l =>
    ((finProdFinEquiv.symm l : Fin n × Fin q).1,Fin.natAdd r (finProdFinEquiv.symm l).2))

private theorem threshold_injective (t : Fin n) : Function.Injective (atThreshold r q t) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [atThreshold,Fin.addCases_left,Fin.addCases_right] at h ⊢
  · exact congrArg _ (Fin.castAdd_inj.mp h)
  · rename_i i j
    have hv := congrArg Fin.val h
    change i.val = r + (finProdFinEquiv (t,j)).val at hv
    omega
  · rename_i i j
    have hv := congrArg Fin.val h
    change r + (finProdFinEquiv (t,i)).val = j.val at hv
    omega
  · exact congrArg _ (congrArg Prod.snd (finProdFinEquiv.injective ((Fin.natAdd_inj r).mp h)))

theorem locate_roundtrip (ref : Fin n) (i : Fin (r+n*q)) :
    atThreshold r q (locate r q ref i).1 (locate r q ref i).2 = i := by
  induction i using Fin.addCases with
  | left i => simp only [locate,Fin.addCases_left,atThreshold]
  | right i =>
    simp only [locate,Fin.addCases_right,atThreshold,Prod.mk.eta,Equiv.apply_symm_apply]

theorem restricted_basis (ref : Fin n) (i : Fin (r+n*q)) :
    restrictVector (atThreshold r q (locate r q ref i).1) (Pi.single i (1:ℝ)) =
      Pi.single (locate r q ref i).2 1 := by
  funext j
  let loc := locate r q ref i
  change (Pi.single i (1:ℝ) : Vec (r+n*q)) (atThreshold r q loc.1 j) = (Pi.single loc.2 1 : Vec (r+q)) j
  have eq : atThreshold r q loc.1 loc.2 = i := locate_roundtrip ref i
  by_cases hj : j = loc.2
  · rw [hj,eq]
    simp
  · have ne : atThreshold r q loc.1 j ≠ i := fun h => hj (threshold_injective loc.1 (h.trans eq.symm))
    simp [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne hj]

noncomputable def stackDesign (ref : Fin n) (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (i : Fin (r+n*q)) :=
  liftDesign (atThreshold r q (locate r q ref i).1) A

noncomputable def stackStage (r q : ℕ) (ref : Fin n) (i : Fin (r+n*q)) : Stage := chartStage r q (locate r q ref i).2

noncomputable def stackCut (r q : ℕ) (ref : Fin n) (y : Fin n → ℝ) (i : Fin (r+n*q)) : ℝ :=
  y (locate r q ref i).1

/-- Every globally stacked score contribution is exactly its published
likelihood contribution at the selected cutoff, on the same observation. -/
theorem stack_row_eq (ref : Fin n) (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : Fin n → ℝ)
    (π : Vec r) (θ : Fin n → Vec q) (i : Fin (r+n*q)) :
    row (D:=D) (Y:=Y) (stackDesign ref A) (fun _ => a) (stackStage r q ref)
      (fun j => [Pi.single j 1]) reg (stackCut r q ref y) (stack π θ) i =
    let p := locate r q ref i
    observedEntry A a (chartStage r q p.2) [Pi.single p.2 1] reg D Y (y p.1) (Fin.append π (θ p.1)) := by
  unfold row stackDesign stackCut stackStage
  rw [lift_observed,restrict_stack,List.map_singleton,restricted_basis]

theorem stack_row_derivative_eq (ref : Fin n) (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : Fin n → ℝ)
    (π : Vec r) (θ : Fin n → Vec q) (v : Vec (r+n*q)) (i : Fin (r+n*q)) :
    row (D:=D) (Y:=Y) (stackDesign ref A) (fun _ => a) (stackStage r q ref)
      (fun j => [v,Pi.single j 1]) reg (stackCut r q ref y) (stack π θ) i =
    let p := locate r q ref i
    observedEntry A a (chartStage r q p.2) [restrictVector (atThreshold r q p.1) v, Pi.single p.2 1]
      reg D Y (y p.1) (Fin.append π (θ p.1)) := by
  unfold row stackDesign stackCut stackStage
  rw [lift_observed,restrict_stack,List.map_cons,List.map_singleton,restricted_basis]

end DRSelection.FiniteThreshold
