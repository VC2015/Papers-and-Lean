import GaussianBlockJacobian

/-! The score and Hessian are the derivatives of the actual cell log mass.
Differentiating the normalization identities keeps the calculation valid for
the common chart and for arbitrary covariate values. -/
open Filter Set MeasureTheory
open DRSelection.GaussianDyadic DRSelection.Fit
open scoped Topology ContDiff
noncomputable section
namespace DRSelection.Model
variable {d k : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)

/-- A single log-cell entry differentiated along a coefficient line. -/
theorem cellLine (s : Stage) (dirs : List (Vec d)) (i : Fin 3) (x v : Vec d) (z : Vec k) :
    HasDerivAt (fun b : ℝ => likelihoodEntry A a s dirs i (x+b • v,z))
      (likelihoodEntry A a s (v::dirs) i (x,z)) 0 := by
  have path : HasDerivAt (fun b : ℝ => x+b • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have sm : ContDiff ℝ ∞ (fun y => likelihoodEntry A a s dirs i (y,z)) :=
    (smooth_likelihoodEntry A a s dirs i).comp (contDiff_id.prodMk contDiff_const)
  simpa only [zero_smul,add_zero] using
    (((sm.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 path)

private theorem exp_selected (x : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .selection [] 0 (x,z)) = probability .selected (indices A a (x,z)) := by
  change Real.exp (Real.log (probability .selected _)) = _
  exact Real.exp_log (probability_pos .selected _)

private theorem exp_unselected (x : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .selection [] 2 (x,z)) = probability .unselected (indices A a (x,z)) := by
  change Real.exp (Real.log (probability .unselected _)) = _
  exact Real.exp_log (probability_pos .unselected _)

private theorem exp_below (x : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .outcome [] 0 (x,z)) = probability .below (indices A a (x,z)) := by
  change Real.exp (Real.log (probability .below _)) = _
  exact Real.exp_log (probability_pos .below _)

private theorem exp_above (x : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .outcome [] 1 (x,z)) = probability .above (indices A a (x,z)) := by
  change Real.exp (Real.log (probability .above _)) = _
  exact Real.exp_log (probability_pos .above _)

private theorem exp_selected_sum (x : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .selection [] 0 (x,z)) +
      Real.exp (likelihoodEntry A a .selection [] 2 (x,z)) = 1 := by
  rw [exp_selected,exp_unselected]
  change Gaussian.Phi _ + (1 - Gaussian.Phi _) = 1
  ring

/-- Differentiating the sum of the two Bernoulli masses gives a mean-zero
first score for every value of the regressors. -/
theorem selection_weighted_score (x v : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .selection [] 0 (x,z))*likelihoodEntry A a .selection [v] 0 (x,z) +
    Real.exp (likelihoodEntry A a .selection [] 2 (x,z))*likelihoodEntry A a .selection [v] 2 (x,z) = 0 := by
  have der := ((cellLine A a .selection [] 0 x v z).exp).add ((cellLine A a .selection [] 2 x v z).exp)
  have eq : (fun b : ℝ => Real.exp (likelihoodEntry A a .selection [] 0 (x+b • v,z)) +
    Real.exp (likelihoodEntry A a .selection [] 2 (x+b • v,z))) = fun _ => 1 :=
    funext fun _ => exp_selected_sum _ _ _ _
  rw [eq] at der
  simpa only [zero_smul, add_zero] using der.unique (hasDerivAt_const _ _)

theorem selection_cell_center (x v : Vec d) (z : Vec k) :
    let p := probability .selected (indices A a (x,z))
    p * likelihoodEntry A a .selection [v] 0 (x,z) +
      (1-p)*likelihoodEntry A a .selection [v] 2 (x,z) = 0 := by
  have h := selection_weighted_score A a x v z
  rw [exp_selected,exp_unselected] at h
  exact h

/-- A second differentiation gives the conditional information identity
for any two coefficient directions, including off-diagonal entries. -/
theorem selection_cell_information (x u v : Vec d) (z : Vec k) :
    let l := fun dirs i => likelihoodEntry A a .selection dirs i (x,z)
    let p := probability .selected (indices A a (x,z))
    p * (l [u] 0 * l [v] 0 + l [v,u] 0) + (1-p) * (l [u] 2 * l [v] 2 + l [v,u] 2) = 0 := by
  intro l p
  have one i := ((cellLine A a .selection [] i x v z).exp).mul (cellLine A a .selection [u] i x v z)
  have der := (one 0).add (one 2)
  have e : (fun b : ℝ =>
    Real.exp (likelihoodEntry A a .selection [] 0 (x+b • v,z))*likelihoodEntry A a .selection [u] 0 (x+b • v,z) +
    Real.exp (likelihoodEntry A a .selection [] 2 (x+b • v,z))*likelihoodEntry A a .selection [u] 2 (x+b • v,z))
      = fun _ => 0 := funext fun b => selection_weighted_score _ _ _ _ _
  rw [e] at der
  have zero := der.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [zero_smul,add_zero] at zero
  rw [exp_selected,exp_unselected] at zero
  change (p * l [v] 0)*l [u] 0 + p*l [v,u] 0 +
    ((1-p)*l [v] 2*l [u] 2+(1-p)*l [v,u] 2) = 0 at zero
  linarith only [zero]

private theorem exp_outcome_sum (x : Vec d) (z : Vec k) :
    Real.exp (likelihoodEntry A a .outcome [] 0 (x,z)) +
      Real.exp (likelihoodEntry A a .outcome [] 1 (x,z)) = probability .selected (indices A a (x,z)) := by
  rw [exp_below,exp_above]
  change (Gaussian.Phi _ - upperCell _) + upperCell _ = Gaussian.Phi _
  ring

theorem outcome_unselected_score (x v : Vec d) (z : Vec k) :
    likelihoodEntry A a .outcome [v] 2 (x,z) = 0 := by
  change (fderiv ℝ (fun _ : Vec d => (0:ℝ)) x) v = 0
  simp

variable {r q : ℕ}

/-- When selection excludes the second block, the sum of the outcome-cell
masses is constant in every second-stage direction. -/
theorem outcome_selected_score (F : Fin 3 → Fin k → Fin (r+q) → ℝ)
    (a : Fin 3 → Fin k → ℝ) (hz : ∀ j l, F 1 j (Fin.natAdd r l)=0)
    (x : Vec (r+q)) (i : Fin q) (z : Vec k) :
    let u : Vec (r+q) := Pi.single (Fin.natAdd r i) 1
    let ix := indices F a (x,z)
    probability .below ix * likelihoodEntry F a .outcome [u] 0 (x,z) +
      probability .above ix * likelihoodEntry F a .outcome [u] 1 (x,z) = 0 := by
  intro u ix
  have der := ((cellLine F a .outcome [] 0 x u z).exp).add ((cellLine F a .outcome [] 1 x u z).exp)
  have eq : (fun b : ℝ => Real.exp (likelihoodEntry F a .outcome [] 0 (x+b • u,z)) +
      Real.exp (likelihoodEntry F a .outcome [] 1 (x+b • u,z))) = fun _ => probability .selected ix := by
    funext b
    rw [exp_outcome_sum]
    change Gaussian.Phi (predictor F a 1 (x+b • u,z)) = Gaussian.Phi (predictor F a 1 (x,z))
    rw [selection_predictor_chart F a hz,selection_predictor_chart F a hz,map_add,map_smul]
    simp [u]
  rw [eq] at der
  have zero := der.unique (hasDerivAt_const (0:ℝ) (probability .selected ix))
  simp only [zero_smul,add_zero,exp_below,exp_above] at zero
  exact zero

end DRSelection.Model
