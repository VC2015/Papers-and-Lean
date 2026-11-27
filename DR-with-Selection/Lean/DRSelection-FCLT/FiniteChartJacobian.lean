import FiniteHessianAlgebra
import FiniteLikelihoodStack
import FiniteCutoffFit
import GaussianBlockJacobian

/-! One shared selection fit enters all cutoff equations. The equation at
one cutoff is constant in the outcome coefficients of every other cutoff.
Consequently the determinant for the enlarged model factors into the
first-step determinant and the separate outcome Hessian determinants. -/
open Set Matrix MeasureTheory
open DRSelection.Fit DRSelection.Model
noncomputable section
namespace DRSelection.FiniteThreshold
variable {r q k n : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

private theorem restrict_left (t : Fin n) (j : Fin r) :
    restrictVector (atThreshold r q t) (Pi.single (Fin.castAdd (n*q) j) 1) = Pi.single (Fin.castAdd q j) 1 := by
  simpa [locate] using restricted_basis (r:=r) (q:=q) t (Fin.castAdd (n*q) j)

private theorem restrict_right (s t : Fin n) (j : Fin q) :
    restrictVector (atThreshold r q s) (Pi.single (Fin.natAdd r (finProdFinEquiv (t,j))) 1) =
      if s=t then Pi.single (Fin.natAdd r j) 1 else 0 := by
  classical
  by_cases eq : s=t
  · subst t
    simpa only [locate,Fin.addCases_right,Equiv.symm_apply_apply,if_pos rfl] using restricted_basis (r:=r) (q:=q) s (Fin.natAdd r (finProdFinEquiv (s,j)))
  · rw [if_neg eq]
    funext l
    change (Pi.single (Fin.natAdd r (finProdFinEquiv (t,j))) (1:ℝ) : Vec (r+n*q)) (atThreshold r q s l) = 0
    apply Pi.single_eq_of_ne
    induction l using Fin.addCases with
    | left i =>
      intro h
      have hv := congrArg Fin.val h
      simp [atThreshold] at hv
      omega
    | right i =>
      intro h
      simp only [atThreshold,Fin.addCases_right] at h
      exact eq (congrArg Prod.fst (finProdFinEquiv.injective ((Fin.natAdd_inj r).mp h)))

private theorem first_restrict (t : Fin n) (v : Vec (r+n*q)) :
    firstCoordinates r q (restrictVector (atThreshold r q t) v) = firstCoordinates r (n*q) v := by
  funext i
  change v (atThreshold r q t (Fin.castAdd q i)) = _
  simp [atThreshold,firstCoordinates]

private theorem cutoff_zero (P : Measure (Z × W)) (A : Fin 3 → Fin k → Fin r → ℝ)
    (a : Fin 3 → Fin k → ℝ) (s : Stage) (dirs : List (Vec r)) (reg : Z → Vec k)
    (D : Set W) (Y : W → ℝ) (u : ℝ) (x : Vec r) :
    cutoffPopulation P A a s (0::dirs) reg D Y u x = 0 := by
  classical
  unfold cutoffPopulation
  have zero : observedEntry A a s (0::dirs) reg D Y u x = 0 := by
    funext w
    simp [observedEntry,ScoreIncrements.score,likelihoodEntry,parameterEntry]
  simp [zero]

noncomputable def cutoffH₁ (P : Measure (Z × W)) (A : Fin 3 → Fin k → Fin (r+q) → ℝ)
    (a : Fin 3 → Fin k → ℝ) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ) (π : Vec r) :
    Matrix (Fin r) (Fin r) ℝ := fun i j =>
  cutoffPopulation P (selectionDesign r q A) a .selection [Pi.single j 1,Pi.single i 1] reg D Y y π

noncomputable def cutoffH₂ (P : Measure (Z × W)) (A : Fin 3 → Fin k → Fin (r+q) → ℝ)
    (a : Fin 3 → Fin k → ℝ) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ) (π : Vec r)
    (θ : Vec q) : Matrix (Fin q) (Fin q) ℝ := fun i j =>
  cutoffPopulation P A a .outcome [Pi.single (Fin.natAdd r j) 1,Pi.single (Fin.natAdd r i) 1] reg D Y y (Fin.append π θ)

/-- The matrix contains the single first-stage Hessian, a stack of
cross-Jacobians, and the separate threshold Hessians on its lower diagonal. -/
theorem stacked_jacobian_blocks (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ) (reg : Z → Vec k)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (ref : Fin n) (y : Fin n → ℝ) (π : Vec r) (θ : Fin n → Vec q) :
    let J := jacobian P D Y (stackDesign ref A) (fun _ => a) (stackStage r q ref) (fun i => Pi.single i 1)
      reg (stackCut r q ref y) (stack π θ)
    J = lowerChart (cutoffH₁ P A a reg D Y (y ref) π) (J.submatrix (Fin.natAdd r) (Fin.castAdd (n*q)))
      (thresholdBlocks (fun t => cutoffH₂ P A a reg D Y (y t) π (θ t))) := by
  classical
  let J := jacobian P D Y (stackDesign ref A) (fun _ => a) (stackStage r q ref) (fun i => Pi.single i 1)
    reg (stackCut r q ref y) (stack π θ)
  let U := cutoffH₁ P A a reg D Y (y ref) π
  let V := fun t => cutoffH₂ P A a reg D Y (y t) π (θ t)
  have entry (i j : Fin (r+n*q)) : J i j = let p := locate r q ref i
      cutoffPopulation P A a (chartStage r q p.2) [restrictVector (atThreshold r q p.1) (Pi.single j 1),Pi.single p.2 1]
        reg D Y (y p.1) (Fin.append π (θ p.1)) := by
    unfold J jacobian cutoffPopulation
    rw [stack_row_derivative_eq]
  have left (i : Fin r) (j : Fin (r+n*q)) : J (Fin.castAdd (n*q) i) j =
      cutoffPopulation P (selectionDesign r q A) a .selection
        [firstCoordinates r (n*q) (Pi.single j 1),Pi.single i 1] reg D Y (y ref) π := by
    rw [entry]
    simp only [locate,Fin.addCases_left,chartStage_left,cutoffPopulation]
    rw [selection_observed_chart A a hz]
    simp [first_restrict,firstCoordinates_single,firstCoordinates_append]
  have hU (i j : Fin r) : J (Fin.castAdd (n*q) i) (Fin.castAdd (n*q) j) = U i j := by
    rw [left,firstCoordinates_single]
    rfl
  have zero (i : Fin r) (j : Fin (n*q)) : J (Fin.castAdd (n*q) i) (Fin.natAdd r j) = 0 := by
    rw [left,firstCoordinates_single_right,cutoff_zero]
  have diag : J.submatrix (Fin.natAdd r) (Fin.natAdd r) = thresholdBlocks V := by
    ext i j
    obtain ⟨⟨s,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨t,m⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [thresholdBlocks_apply,Matrix.submatrix_apply,entry]
    simp only [locate,Fin.addCases_right,Equiv.symm_apply_apply,chartStage_right,restrict_right]
    by_cases h : s=t
    · subst t
      simp [V,cutoffH₂]
    · simp [h,cutoff_zero]
  exact (lowerChart_eq U hU zero).trans (congrArg (lowerChart U (J.submatrix (Fin.natAdd r) (Fin.castAdd (n*q)))) diag)

theorem stacked_cross_entry (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ) (reg : Z → Vec k)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (ref : Fin n) (y : Fin n → ℝ) (π : Vec r) (θ : Fin n → Vec q) (t : Fin n) (i : Fin q) (j : Fin r) :
    jacobian P D Y (stackDesign ref A) (fun _ => a) (stackStage r q ref) (fun l => Pi.single l 1)
      reg (stackCut r q ref y) (stack π θ) (Fin.natAdd r (finProdFinEquiv (t,i))) (Fin.castAdd (n*q) j) =
      cutoffPopulation P A a .outcome [Pi.single (Fin.castAdd q j) 1,Pi.single (Fin.natAdd r i) 1] reg D Y
        (y t) (Fin.append π (θ t)) := by
  unfold jacobian cutoffPopulation
  rw [stack_row_derivative_eq]
  simp only [locate,Fin.addCases_right,Equiv.symm_apply_apply,chartStage_right,restrict_left]

theorem stacked_jacobian_det (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ) (reg : Z → Vec k)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (ref : Fin n) (y : Fin n → ℝ) (π : Vec r) (θ : Fin n → Vec q) :
    (jacobian P D Y (stackDesign ref A) (fun _ => a) (stackStage r q ref) (fun i => Pi.single i 1)
      reg (stackCut r q ref y) (stack π θ)).det = (cutoffH₁ P A a reg D Y (y ref) π).det *
        ∏ t, (cutoffH₂ P A a reg D Y (y t) π (θ t)).det := by
  rw [stacked_jacobian_blocks P D Y reg A a hz ref y π θ,det_lowerChart,thresholdBlocks_det]

theorem stacked_jacobian_nonsingular (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ) (reg : Z → Vec k)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (ref : Fin n) (y : Fin n → ℝ) (π : Vec r) (θ : Fin n → Vec q)
    (h₁ : (cutoffH₁ P A a reg D Y (y ref) π).det ≠ 0)
    (h₂ : ∀ t, (cutoffH₂ P A a reg D Y (y t) π (θ t)).det ≠ 0) :
    (jacobian P D Y (stackDesign ref A) (fun _ => a) (stackStage r q ref) (fun i => Pi.single i 1)
      reg (stackCut r q ref y) (stack π θ)).det ≠ 0 := by
  rw [stacked_jacobian_det P D Y reg A a hz ref y π θ]
  exact mul_ne_zero h₁ (Finset.prod_ne_zero_iff.mpr fun i _ => h₂ i)

/-- The full inverse uses one inverse of the first-step Hessian and one
inverse for each outcome fit; the lower-left block propagates the common
selection estimate to all thresholds. -/
theorem stacked_jacobian_inverse (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ) (reg : Z → Vec k)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (ref : Fin n) (y : Fin n → ℝ) (π : Vec r) (θ : Fin n → Vec q)
    (h₁ : (cutoffH₁ P A a reg D Y (y ref) π).det ≠ 0)
    (h₂ : ∀ t, (cutoffH₂ P A a reg D Y (y t) π (θ t)).det ≠ 0) :
    let J := jacobian P D Y (stackDesign ref A) (fun _ => a) (stackStage r q ref) (fun i => Pi.single i 1)
      reg (stackCut r q ref y) (stack π θ)
    J⁻¹ = (JointScore.inverseBlock (cutoffH₁ P A a reg D Y (y ref) π)⁻¹ (J.submatrix (Fin.natAdd r) (Fin.castAdd (n*q)))
      (thresholdBlocks fun t => (cutoffH₂ P A a reg D Y (y t) π (θ t))⁻¹)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  exact (congrArg Inv.inv (stacked_jacobian_blocks P D Y reg A a hz ref y π θ)).trans (finiteJacobian_inv _ _ _ h₁ h₂)

end DRSelection.FiniteThreshold
