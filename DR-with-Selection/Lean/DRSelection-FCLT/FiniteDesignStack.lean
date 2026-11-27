import FiniteFittedCLT
import ChartSelection

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Fit DRSelection.Model
open scoped Topology BigOperators ContDiff
noncomputable section
namespace DRSelection.FiniteThreshold
variable {d n k r q m : ℕ} {Z W : Type*}

/-- Pull a coefficient vector back to the coordinates used at one threshold. -/
noncomputable def restrictVector (e : Fin m → Fin d) : Vec d →L[ℝ] Vec m :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (e j))

noncomputable def liftDesign (e : Fin m → Fin d) (A : Fin 3 → Fin k → Fin m → ℝ) :
    Fin 3 → Fin k → Fin d → ℝ :=
  fun i j l => ∑ v, if e v = l then A i j v else 0

theorem lift_indices (e : Fin m → Fin d) (A : Fin 3 → Fin k → Fin m → ℝ)
    (a : Fin 3 → Fin k → ℝ) (x : Vec d) (z : Vec k) :
    indices (liftDesign e A) a (x,z) = indices A a (restrictVector e x,z) := by
  have eq (i : Fin 3) : predictor (liftDesign e A) a i (x,z) = predictor A a i (restrictVector e x,z) := by
    unfold predictor
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    simp only [liftDesign,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    simp [ite_mul,Finset.sum_ite_eq,restrictVector]
  exact Prod.ext (eq _) (Prod.ext (eq _) (eq _))

theorem lift_entry (e : Fin m → Fin d) (A : Fin 3 → Fin k → Fin m → ℝ)
    (a : Fin 3 → Fin k → ℝ) (s : Stage) (dirs : List (Vec d)) (z : Vec k) (i : Fin 3) (x : Vec d) :
    likelihoodEntry (liftDesign e A) a s dirs i (x,z) =
      likelihoodEntry A a s (dirs.map (restrictVector e)) i (restrictVector e x,z) := by
  induction dirs generalizing x with
  | nil => exact congrArg (contribution s i) (lift_indices e A a x z)
  | cons v vs ih =>
    let f (u : Vec m) := likelihoodEntry A a s (vs.map (restrictVector e)) i (u,z)
    have diff : Differentiable ℝ f :=
      ((smooth_likelihoodEntry A a s _ i).comp (contDiff_id.prodMk (contDiff_const (c:=z)))).differentiable (by simp)
    change (fderiv ℝ (fun u => likelihoodEntry (liftDesign e A) a s vs i (u,z)) x) v = (fderiv ℝ f (restrictVector e x)) (restrictVector e v)
    rw [show (fun u => likelihoodEntry (liftDesign e A) a s vs i (u,z)) = f ∘ restrictVector e from funext ih]
    rw [((diff _).hasFDerivAt.comp x (restrictVector e).hasFDerivAt).fderiv]
    rfl

theorem lift_observed (e : Fin m → Fin d) (A : Fin 3 → Fin k → Fin m → ℝ)
    (a : Fin 3 → Fin k → ℝ) (s : Stage) (dirs : List (Vec d)) (reg : Z → Vec k)
    (D : Set W) (Y : W → ℝ) (y : ℝ) (x : Vec d) :
    observedEntry (liftDesign e A) a s dirs reg D Y y x =
      observedEntry A a s (dirs.map (restrictVector e)) reg D Y y (restrictVector e x) := by
  funext w
  unfold observedEntry DRSelection.ScoreIncrements.score
  split_ifs <;> apply lift_entry

/-- Stack the one selection coefficient and all threshold-specific outcome
coefficients, using one copy of the common first step. -/
noncomputable def stack (π : Vec r) (θ : Fin n → Vec q) : Vec (r+n*q) :=
  Fin.append π (fun j => θ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

noncomputable def atThreshold (r q : ℕ) (t : Fin n) : Fin (r+q) → Fin (r+n*q) :=
  Fin.addCases (Fin.castAdd (n*q)) (fun j => Fin.natAdd r (finProdFinEquiv (t,j)))

@[simp] theorem restrict_stack (t : Fin n) (π : Vec r) (θ : Fin n → Vec q) :
    restrictVector (atThreshold r q t) (stack π θ) = Fin.append π (θ t) := by
  funext j
  change stack π θ (atThreshold r q t j) = _
  induction j using Fin.addCases with
  | left i => simp only [stack,atThreshold,Fin.addCases_left,Fin.append_left]
  | right i => simp only [stack,atThreshold,Fin.addCases_right,Fin.append_right,Equiv.symm_apply_apply]

theorem stack_inBox (π : Vec r) (θ : Fin n → Vec q) (hπ : InBox π) (hθ : ∀ t, InBox (θ t)) :
    InBox (stack π θ) := append_inBox _ _ hπ (fun _ => hθ _ _)

theorem continuous_stack : Continuous fun p : Vec r × (Fin n → Vec q) => stack p.1 p.2 := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left j => simpa [stack] using (continuous_apply j).comp (continuous_fst (X:=Vec r) (Y:=Fin n → Vec q))
  | right j =>
    simp only [stack,Fin.append_right]
    exact ((continuous_apply (finProdFinEquiv.symm j).2 : Continuous (fun a : Vec q => a _))).comp
      ((continuous_apply (finProdFinEquiv.symm j).1).comp (continuous_snd (X:=Vec r) (Y:=Fin n → Vec q)))

theorem stack_converges {T : Type*} {l : Filter T} (π : Vec r) (θ : Fin n → Vec q)
    (πhat : T → Vec r) (fit : T → Fin n → Vec q) (first : Tendsto πhat l (𝓝 π))
    (second : ∀ t, Tendsto (fun p => fit p t) l (𝓝 (θ t))) :
    Tendsto (fun p => stack (πhat p) (fit p)) l (𝓝 (stack π θ)) :=
  continuous_stack.continuousAt.tendsto.comp (first.prodMk_nhds (tendsto_pi_nhds.mpr second))

end DRSelection.FiniteThreshold
