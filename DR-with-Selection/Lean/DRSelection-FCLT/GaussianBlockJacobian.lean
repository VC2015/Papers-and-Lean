import TriangularChartMatrix
import ChartSelection
import PopulationLikelihoodMatrix

/-! The first-stage Hessian is common to every wage threshold, and its
derivative in an outcome coefficient is zero for each observation. Averaging
these identities gives the paper's sample and population block Jacobians. -/
open Set Matrix MeasureTheory
open DRSelection.IntervalPaths DRSelection.TwoStep
open DRSelection.Fit DRSelection.JointScore DRSelection.GaussianDyadic DRSelection.FCLT.BracketULLN
noncomputable section
namespace DRSelection.Model
variable {r q k : ℕ} {Z W O : Type*}

theorem selection_cells (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (dirs : List (Vec r)) (z : Vec k) (x : Vec r) :
    likelihoodEntry A a .selection dirs 0 (x,z) = likelihoodEntry A a .selection dirs 1 (x,z) := by
  induction dirs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    change fderiv ℝ (fun t => likelihoodEntry A a .selection vs 0 (t,z)) x v =
      fderiv ℝ (fun t => likelihoodEntry A a .selection vs 1 (t,z)) x v
    rw [funext ih]

theorem observed_selection_threshold (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (dirs : List (Vec r)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (t s : ℝ) (θ : Vec r) :
    observedEntry A a .selection dirs reg D Y t θ = observedEntry A a .selection dirs reg D Y s θ := by
  classical
  funext w
  simp only [observedEntry,ScoreIncrements.score,selection_cells A a dirs (reg w.1) θ,ite_self]

private theorem zero_direction (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (s : Stage) (dirs : List (Vec r)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (t : ℝ) (θ : Vec r) :
    observedEntry A a s (0::dirs) reg D Y t θ = 0 := by
  classical
  funext w
  simp only [observedEntry,ScoreIncrements.score,likelihoodEntry,parameterEntry,map_zero,ite_self,Pi.zero_apply]

noncomputable def chartMeanJacobian (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (mean : ((Z × W) → ℝ) → ℝ) (t : ℝ)
    (x : Vec (r+q)) : Matrix (Fin (r+q)) (Fin (r+q)) ℝ :=
  fun i j => mean (observedEntry A a (chartStage r q i) [Pi.single j 1,Pi.single i 1] reg D Y t x)

noncomputable def firstMeanHessian (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (mean : ((Z × W) → ℝ) → ℝ) (π : Vec r) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => mean (observedEntry A a .selection [Pi.single j 1,Pi.single i 1] reg D Y 0 π)

/-- Any averaging operation that annihilates the zero function preserves
the block identities. This includes evaluation, empirical means and population integrals. -/
theorem gaussian_chart_jacobian (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (mean : ((Z × W) → ℝ) → ℝ) (hzero : mean 0 = 0) (t : ℝ) (x : Vec (r+q)) :
    let J := chartMeanJacobian A a reg D Y mean t x
    J = lowerChart (firstMeanHessian (selectionDesign r q A) a reg D Y mean (firstCoordinates r q x))
      (J.submatrix (Fin.natAdd r) (Fin.castAdd q)) (J.submatrix (Fin.natAdd r) (Fin.natAdd r)) := by
  dsimp only
  apply lowerChart_eq
  · intro i j
    unfold chartMeanJacobian firstMeanHessian
    rw [chartStage_left,selection_observed_chart A a hz]
    simp only [List.map_cons,List.map_nil,firstCoordinates_single]
    rw [observed_selection_threshold _ _ _ _ _ _ t 0]
  · intro i j
    unfold chartMeanJacobian
    rw [chartStage_left,selection_observed_chart A a hz]
    simp only [List.map_cons,List.map_nil,firstCoordinates_single_right,zero_direction,hzero]

theorem gaussian_sample_jacobian_blocks (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (X : ℕ → O → Z × W) (n : ℕ) (o : O) (t : ℝ) (x : Vec (r+q)) :
    let avg := fun f => DRSelection.FCLT.BracketULLN.average X f n o
    let J := chartMeanJacobian A a reg D Y avg t x
    HasFDerivAt (fun u i => avg (observedEntry A a (chartStage r q i) [Pi.single i 1] reg D Y t u))
      (matrixPathMap (lowerChart (firstMeanHessian (selectionDesign r q A) a reg D Y avg (firstCoordinates r q x))
        (J.submatrix (Fin.natAdd r) (Fin.castAdd q)) (J.submatrix (Fin.natAdd r) (Fin.natAdd r)))) x := by
  dsimp only
  rw [←gaussian_chart_jacobian A a hz reg D Y _ (by simp [DRSelection.FCLT.BracketULLN.average]) t x]
  exact sample_score_fderiv A a _ _ reg D Y t x X n o

theorem gaussian_population_jacobian_blocks [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (A : Fin 3 → Fin k → Fin (r+q) → ℝ)
    (a : Fin 3 → Fin k → ℝ) (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (cs : IsCompact S) (sup : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (t : ℝ) (x : Vec (r+q)) :
    let avg := fun f : Z × W → ℝ => ∫ w, f w ∂P
    let J := chartMeanJacobian A a reg D Y avg t x
    HasFDerivAt (fun u i => avg (observedEntry A a (chartStage r q i) [Pi.single i 1] reg D Y t u))
      (matrixPathMap (lowerChart (firstMeanHessian (selectionDesign r q A) a reg D Y avg (firstCoordinates r q x))
        (J.submatrix (Fin.natAdd r) (Fin.castAdd q)) (J.submatrix (Fin.natAdd r) (Fin.natAdd r)))) x := by
  dsimp only
  rw [←gaussian_chart_jacobian A a hz reg D Y _ (by simp) t x]
  exact population_score_fderiv P A a _ _ reg mr S cs sup D hD Y hY t x

/-- At the stacked truth the common first-stage Hessian and the threshold's
second-stage Hessian alone determine nonsingularity of the full Jacobian. -/
theorem gaussian_chart_det [MeasurableSpace Z] [MeasurableSpace W] (P : Measure (Z × W))
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (reg : Z → Vec k)
    (D : Set W) (Y : W → ℝ) (t : ℝ) (π : Vec r) (θ : Vec q) :
    let avg := fun f : Z × W → ℝ => ∫ w, f w ∂P
    let J := chartMeanJacobian A a reg D Y avg t (Fin.append π θ)
    J.det = (firstMeanHessian (selectionDesign r q A) a reg D Y avg π).det *
      (J.submatrix (Fin.natAdd r) (Fin.natAdd r)).det := by
  dsimp only
  have h := gaussian_chart_jacobian A a hz reg D Y (fun f => ∫ w, f w ∂P) (by simp) t (Fin.append π θ)
  simpa only [det_lowerChart,firstCoordinates_append] using congrArg Matrix.det h

/-- Evaluating the negative inverse of the full Gaussian score Jacobian
on an arbitrary bounded score path gives the paper's second-stage
influence formula, with its actual population Hessians and cross-Jacobian. -/
theorem gaussian_second_influence [MeasurableSpace Z] [MeasurableSpace W] (P : Measure (Z × W))
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (reg : Z → Vec k)
    (D : Set W) (Y : W → ℝ) (π : Vec r) (θ : Interval → Vec q)
    (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ))
    (actual : ∀ t : Interval, pathMatrix H t =
      chartMeanJacobian A a reg D Y (fun f => ∫ w, f w ∂P) t (Fin.append π (θ t)))
    (h₁ : (firstMeanHessian (selectionDesign r q A) a reg D Y (fun f => ∫ w, f w ∂P) π).det ≠ 0)
    (h₂ : ∀ t : Interval, ((chartMeanJacobian A a reg D Y (fun f => ∫ w, f w ∂P) t
      (Fin.append π (θ t))).submatrix (Fin.natAdd r) (Fin.natAdd r)).det ≠ 0) :
    let U := firstMeanHessian (selectionDesign r q A) a reg D Y (fun f => ∫ w, f w ∂P) π
    let C := fun i j => H (Fin.natAdd r i) (Fin.castAdd q j)
    let V := fun i j => H (Fin.natAdd r i) (Fin.natAdd r j)
    ∃ (hH : ∀ t, (pathMatrix H t).det ≠ 0) (hV : ∀ t, (pathMatrix V t).det ≠ 0),
      ∀ z : Fin (r+q) → Path,
        secondBlock (-(embeddedMatrixOp (inversePathField H hH) z)) =
          embeddedMatrixOp (secondStepCoefficients U⁻¹ C (inversePathField V hV)) z ∧
        secondBlock (-(embeddedMatrixOp (inversePathField H hH) z)) =
          -(scoreInverse (embeddedMatrixOp (constantMatrixField U⁻¹))
            (embeddedMatrixOp C) (embeddedMatrixOp (inversePathField V hV)) z).2 := by
  let avg := fun f : Z × W → ℝ => ∫ w, f w ∂P
  let C := fun i j => H (Fin.natAdd r i) (Fin.castAdd q j)
  let V := fun i j => H (Fin.natAdd r i) (Fin.natAdd r j)
  let U := firstMeanHessian (selectionDesign r q A) a reg D Y avg π
  have hV t : (pathMatrix V t).det ≠ 0 := by
    change ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.natAdd r)).det ≠ 0
    rw [actual]
    exact h₂ t
  have decomp t : pathMatrix H t = lowerChart U (pathMatrix C t) (pathMatrix V t) := by
    change pathMatrix H t = lowerChart U
      ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.castAdd q))
      ((pathMatrix H t).submatrix (Fin.natAdd r) (Fin.natAdd r))
    rw [actual]
    simpa only [firstCoordinates_append] using
      gaussian_chart_jacobian A a hz reg D Y avg (by simp [avg]) t (Fin.append π (θ t))
  obtain ⟨hH,e⟩ := lowerChart_signed_influence H U C V h₁ hV decomp
  exact ⟨hH,hV,e⟩

end DRSelection.Model
