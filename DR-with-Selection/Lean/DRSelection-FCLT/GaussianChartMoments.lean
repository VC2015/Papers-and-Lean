import IntervalSelectionDesign
import GaussianScoreIdentities
import ConditionalCellValues
import TwoStepGaussian

open MeasureTheory ProbabilityTheory Filter Set Matrix Classical
open DRSelection.GaussianDyadic DRSelection.Model DRSelection.Fit DRSelection.JointScore
open scoped Topology ProbabilityTheory Matrix
noncomputable section
namespace DRSelection.IntervalDR.Design
variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ} (s : Design μ P κ r q k)

noncomputable def actualFirstEntry (dirs : List (Vec r)) : Z × W → ℝ :=
  observedEntry (selectionDesign r q s.A) s.a .selection dirs s.reg s.D s.Y 0 s.π

noncomputable def actualFirstScore (i : Fin r) := s.actualFirstEntry [Pi.single i 1]

noncomputable def actualSecondScore (i : Fin q) (t : Interval) : Z × W → ℝ :=
  observedEntry s.A s.a .outcome [Pi.single (Fin.natAdd r i) 1] s.reg s.D s.Y t (s.truth t)

noncomputable def actualFirstHessian : Matrix (Fin r) (Fin r) ℝ :=
  firstMeanHessian (selectionDesign r q s.A) s.a s.reg s.D s.Y (fun f => ∫ w, f w ∂P ⊗ₘ κ) s.π

private noncomputable def fstCell (ds : List (Vec r)) (z : Z) (i : Fin 3) :=
  likelihoodEntry (selectionDesign r q s.A) s.a .selection ds i (s.π,s.reg z)

private noncomputable def fstProb (z : Z) := probability .selected (indices (selectionDesign r q s.A) s.a (s.π,s.reg z))

private theorem first_spec : ∀ᵐ z ∂P, (κ z).real s.D = s.fstProb z := by
  let t : Interval := ⟨0,by norm_num⟩
  filter_upwards [s.correctCells t] with z h
  rw [h.1]
  change Gaussian.Phi (predictor s.A s.a 1 (Fin.append s.π (s.θ t),s.reg z)) = _
  rw [selection_predictor_chart s.A s.a s.selectionOnly,firstCoordinates_append]
  rfl

private theorem first_value (ds : List (Vec r)) (z : Z) (w : W) :
    s.actualFirstEntry ds (z,w) = (if w ∈ s.D then s.fstCell ds z 0 else s.fstCell ds z 2) := by
  unfold actualFirstEntry observedEntry ScoreIncrements.score fstCell
  simp only [selection_cells,ite_self]

private theorem obsLp {d : ℕ} (A : Fin 3 → Fin k → Fin d → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (y : ℝ) (x : Vec d) :
    MemLp (observedEntry A s.a stage dirs s.reg s.D s.Y y x) 2 (P ⊗ₘ κ) := by
  obtain ⟨B,bd⟩ := line_bound A s.a stage dirs s.reg s.support s.compactSupport s.inSupport s.D s.Y y x 0
  apply MemLp.of_bound (measurable_observedEntry A s.a stage dirs s.reg s.measurableReg s.D s.measurableD
    s.Y s.measurableY y x).aestronglyMeasurable B
  apply ae_of_all
  intro w
  simpa only [zero_smul,add_zero,Real.norm_eq_abs] using bd 0 (by constructor <;> norm_num) w

private theorem firstLp (ds : List (Vec r)) : MemLp (s.actualFirstEntry ds) 2 (P ⊗ₘ κ) :=
  s.obsLp (selectionDesign r q s.A) .selection ds 0 s.π

private theorem secondLp (i : Fin q) (t : Interval) : MemLp (s.actualSecondScore i t) 2 (P ⊗ₘ κ) :=
  s.obsLp s.A .outcome [Pi.single (Fin.natAdd r i) 1] t (s.truth t)

theorem actual_first_mean (i : Fin r) : (∫ w, s.actualFirstScore i w ∂P ⊗ₘ κ) = 0 := by
  let d : Vec r := Pi.single i 1
  change (∫ w, s.actualFirstEntry [d] w ∂P ⊗ₘ κ) = 0
  rw [Measure.integral_compProd ((s.firstLp [d]).integrable (by norm_num))]
  apply integral_eq_zero_of_ae
  filter_upwards [s.first_spec] with z hz
  change (∫ w, s.actualFirstEntry [d] (z,w) ∂κ z) = 0
  simp_rw [first_value]
  rw [integrate_binaryValue (κ z) s.D s.measurableD _ _ _ hz]
  exact selection_cell_center _ _ s.π d (s.reg z)

/-- Conditional first-stage information equals minus the actual Hessian,
entry by entry. Both matrices are integrated over the joint observations. -/
theorem actual_first_information (i j : Fin r) :
    (∫ w, s.actualFirstScore i w * s.actualFirstScore j w ∂P ⊗ₘ κ) = -s.actualFirstHessian i j := by
  let u : Vec r := Pi.single i 1
  let v : Vec r := Pi.single j 1
  let f (w : Z × W) := s.actualFirstEntry [u] w*s.actualFirstEntry [v] w
  let H := s.actualFirstEntry [v,u]
  have intF : Integrable f (P ⊗ₘ κ) := (s.firstLp [u]).integrable_mul (s.firstLp [v])
  have intH : Integrable H (P ⊗ₘ κ) := (s.firstLp [v,u]).integrable (by norm_num)
  have both : (∫ w, (f+H) w ∂P ⊗ₘ κ) = 0 := by
    rw [Measure.integral_compProd (intF.add intH)]
    apply integral_eq_zero_of_ae
    filter_upwards [s.first_spec] with z hz
    let m (i : Fin 3) := s.fstCell [u] z i*s.fstCell [v] z i+s.fstCell [v,u] z i
    have point (w : W) : (f+H) (z,w) = if w ∈ s.D then m 0 else m 2 := by
      dsimp only [Pi.add_apply,f,H,m]
      simp only [first_value]
      split_ifs <;> rfl
    simp_rw [point]
    rw [integrate_binaryValue (κ z) s.D s.measurableD _ _ _ hz]
    exact selection_cell_information (selectionDesign r q s.A) s.a s.π u v (s.reg z)
  rw [integral_add' intF intH] at both
  exact eq_neg_of_add_eq_zero_left both

private theorem conditional_weighted_second (j : Fin q) (t : Interval) (z : Z)
    (sel un : ℝ) (h : (κ z).real s.D = probability .selected (indices s.A s.a (s.truth t,s.reg z)) ∧
    (κ z).real (s.D ∩ s.Y ⁻¹' Iic (t:ℝ)) = probability .below (indices s.A s.a (s.truth t,s.reg z))) :
    (∫ w, (if w ∈ s.D then sel else un)*s.actualSecondScore j t (z,w) ∂κ z) = 0 := by
  let d : Vec (r+q) := Pi.single (Fin.natAdd r j) 1
  let g (l : Fin 3) := likelihoodEntry s.A s.a .outcome [d] l (s.truth t,s.reg z)
  let m (l : Fin 3) := (if l = 2 then un else sel)*g l
  let ix := indices s.A s.a (s.truth t,s.reg z)
  have point (w : W) : (if w ∈ s.D then sel else un)*s.actualSecondScore j t (z,w) = cellValue s.D s.Y t m w := by
    by_cases hds : w ∈ s.D <;> by_cases hy : s.Y w ≤ t.val <;>
      simp [actualSecondScore,observedEntry,ScoreIncrements.score,hds,hy,cellValue,m,d,g]
  simp_rw [point]
  rw [integrate_cellValue (κ z) s.D s.measurableD s.Y s.measurableY t ix m h.1 h.2]
  have h0 : g 2=0 := outcome_unselected_score s.A s.a (s.truth t) d (s.reg z)
  have cen : probability .below ix*g 0+probability .above ix*g 1=0 :=
    outcome_selected_score s.A s.a s.selectionOnly (s.truth t) j (s.reg z)
  simp only [m,Fin.reduceEq,if_false,if_true,h0,mul_zero,add_zero]
  linear_combination sel * cen

theorem actual_second_mean (j : Fin q) (t : Interval) : (∫ w, s.actualSecondScore j t w ∂P ⊗ₘ κ) = 0 := by
  rw [Measure.integral_compProd ((s.secondLp j t).integrable (by norm_num))]
  apply integral_eq_zero_of_ae
  filter_upwards [s.correctCells t] with z hz
  simpa using s.conditional_weighted_second j t z 1 1 hz

theorem actual_cross_score_zero (i : Fin r) (j : Fin q) (t : Interval) :
    (∫ w, s.actualFirstScore i w * s.actualSecondScore j t w ∂P ⊗ₘ κ) = 0 := by
  change (∫ w, (s.actualFirstEntry [Pi.single i 1] * s.actualSecondScore j t) w ∂P ⊗ₘ κ) = 0
  rw [Measure.integral_compProd ((s.firstLp [Pi.single i 1]).integrable_mul (s.secondLp j t))]
  apply integral_eq_zero_of_ae
  filter_upwards [s.correctCells t] with z hz
  change (∫ w, s.actualFirstEntry [Pi.single i 1] (z,w)*s.actualSecondScore j t (z,w) ∂κ z) = 0
  simp_rw [first_value]
  exact s.conditional_weighted_second j t z _ _ hz

/-- The mixed score family used in the estimator theorem consists exactly
of the common first score and the threshold-specific outcome scores. -/
theorem actual_score_rows :
    (fun i (t : Interval) => ScoreIncrements.score s.D s.Y (s.scoreCells i) t (s.truth t)) =
      stackedScores s.actualFirstScore s.actualSecondScore := by
  funext i t
  induction i using Fin.addCases with
  | left i =>
    change observedEntry s.A s.a (chartStage r q (Fin.castAdd q i))
      [Pi.single (Fin.castAdd q i) 1] s.reg s.D s.Y t (s.truth t) =
        Sum.elim s.actualFirstScore (fun j => s.actualSecondScore j t) (finSumFinEquiv.symm (Fin.castAdd q i))
    rw [chartStage_left,selection_observed_chart _ _ s.selectionOnly]
    simp only [List.map_cons,List.map_nil,firstCoordinates_single,truth,firstCoordinates_append,
      finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl]
    exact observed_selection_threshold _ _ _ _ _ _ t 0 s.π
  | right j =>
    change observedEntry s.A s.a (chartStage r q (Fin.natAdd r j))
      [Pi.single (Fin.natAdd r j) 1] s.reg s.D s.Y t (s.truth t) =
        Sum.elim s.actualFirstScore (fun i => s.actualSecondScore i t) (finSumFinEquiv.symm (Fin.natAdd r j))
    rw [chartStage_right,finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The raw Gaussian score kernel in the actual design has first block
minus the population first-stage Hessian, two zero cross blocks and an
unrestricted second-score cross moment at every threshold pair. -/
theorem actual_score_kernel :
    scoreKernel (P ⊗ₘ κ) (fun i (t : Interval) => ScoreIncrements.score s.D s.Y (s.scoreCells i) t (s.truth t)) =
      twoStepRawKernel s.actualFirstHessian (rawSecondMoment (P ⊗ₘ κ) s.actualSecondScore) := by
  rw [s.actual_score_rows]
  exact stack_score_kernel _ _ _ _ s.actual_first_mean s.actual_second_mean s.actual_first_information
    s.actual_cross_score_zero

end DRSelection.IntervalDR.Design
