import DonskerPaperProduct

/-! The finite-dimensional first step of the multiplier bootstrap may be
read at any outcome threshold. We verify this on one data event of outer
probability tending to one, uniformly in the multiplier draws. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Fit DRSelection.Model DRSelection.IntervalPaths DRSelection.GaussianDyadic
open DRSelection.TwoStep DRSelection.JointBootstrap DRSelection.JointScore DRSelection.ScoreIncrements
open DRSelection.OracleBootstrap DRSelection.StochasticZ DRSelection.FCLT.BracketULLN
open scoped Topology Matrix BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W}
  [IsMarkovKernel κ] {r q k : ℕ}

private theorem fitted_sample_nonsingular (s : Design μ P κ r q k) (e : Estimator s) :
    ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure), ∀ t : Interval,
      (chartMeanJacobian s.A s.a s.reg s.D s.Y (fun f => average s.X f p.1 p.2) t (e.fitted p t)).det ≠ 0 := by
  obtain ⟨_,box,truthIn,fitIn,_,_,ct,con⟩ := gaussian_chart_roots_from_design
    (μ : Measure Ω) P κ s.X s.D s.Y s.sample s.reg s.measurableReg s.support s.compactSupport s.inSupport
    s.A s.a s.selectionOnly s.π s.θ s.K₁ s.K₂ s.compact₁ s.box₁ s.interior₁ s.compact₂ s.box₂ s.interior₂
    _ s.firstHessian s.correctCells s.identification e.selection e.outcome (Eventually.of_forall e.admissible)
    e.maximizesSelection e.maximizesOutcome
  have ns (t : Interval) : (populationJacobian s t).det ≠ 0 := by
    have decomp := gaussian_chart_det (P ⊗ₘ κ) s.A s.a s.selectionOnly s.reg s.D s.Y t s.π (s.θ t)
    change (chartMeanJacobian s.A s.a s.reg s.D s.Y _ t (Fin.append s.π (s.θ t))).det ≠ 0
    rw [decomp]
    apply mul_ne_zero s.firstHessian
    simpa only [Matrix.submatrix,chartMeanJacobian,chartStage_right] using s.secondHessian t
  have truthCt : Continuous s.truth := by
    exact continuous_pi fun i => Fin.addCases (fun j => by simpa only [Design.truth,Fin.append_left] using
      (continuous_const : Continuous (fun _ : Interval => s.π j))) (fun j => by
      simpa only [Design.truth,Fin.append_right] using (continuous_apply j).comp ct) i
  have fb : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ t, InBox (e.fitted p t) := fitIn.mono fun _ ho t => box _ (ho t)
  let reg i j : CellRegular (s.jacobianCells i j) := regular_likelihood_entries s.A s.a (chartStage r q i) [_,_]
    s.reg s.measurableReg s.support s.compactSupport s.inSupport
  exact (fitted_hessian_inverse (μ : Measure Ω) (P ⊗ₘ κ) s.X s.D s.Y s.sample s.jacobianCells reg
    s.truth (fun t => box _ (truthIn t)) truthCt e.fitted fb con ns).1

/-- On a common high-probability data event the first block of the feasible
multiplier update equals the selection-only Newton step for every draw
and every threshold. This also identifies the finite-sample update that
appears in the natural-parameter delta theorem. -/
theorem fitted_multiplier_selection_update (s : Design μ P κ r q k) (e : Estimator s)
    {V : ℕ → Type*} (w : ∀ n, Fin n → V n → ℝ) :
    ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      let U := firstMeanHessian (selectionDesign r q s.A) s.a s.reg s.D s.Y
        (fun f => average s.X f p.1 p.2) (e.selection p)
      let row := fun j : Fin r => observedEntry (selectionDesign r q s.A) s.a .selection
        [Pi.single j 1] s.reg s.D s.Y 0 (e.selection p)
      ∀ (v : V p.1) (i : Fin r) (t : Time), multiplierChange s e (w p.1) p.2 v (i.castAdd q) t =
        -(U⁻¹ *ᵥ (fun j => Real.sqrt p.1 * DRSelection.Inference.increment
          (fun l => w p.1 l v - (p.1:ℝ)⁻¹ * ∑ b, w p.1 b v)
          (fun l : Fin p.1 => row j (s.X l.val p.2)))) i := by
  filter_upwards [fitted_sample_nonsingular s e] with p good
  intro U row
  let J := fun t : Interval => chartMeanJacobian s.A s.a s.reg s.D s.Y
    (fun f => average s.X f p.1 p.2) t (e.fitted p t)
  let C := fun t => (J t).submatrix (Fin.natAdd r) (Fin.castAdd q)
  let V₂ := fun t => (J t).submatrix (Fin.natAdd r) (Fin.natAdd r)
  have decomp (t : Interval) : J t = lowerChart U (C t) (V₂ t) := by
    have eq := gaussian_chart_jacobian s.A s.a s.selectionOnly s.reg s.D s.Y
      (fun f => average s.X f p.1 p.2) (by simp [DRSelection.FCLT.BracketULLN.average]) t (e.fitted p t)
    simpa only [Estimator.fitted,firstCoordinates_append] using eq
  have hUV (t : Interval) : U.det ≠ 0 ∧ (V₂ t).det ≠ 0 := by
    have g : (J t).det ≠ 0 := good t
    rwa [decomp t,det_lowerChart,mul_ne_zero_iff] at g
  have entry (t : Interval) (i : Fin r) (j : Fin (r+q)) :
      (J t)⁻¹ (i.castAdd q) j = Fin.addCases (U⁻¹ i) (fun _ => (0:ℝ)) j := by
    rw [decomp t,inv_lowerChart _ _ _ (hUV t).1 (hUV t).2]
    induction j using Fin.addCases <;> simp [inverseBlock]
  let fit := fun n o => chartPaths (e.fitted (n,o))
  have box (t : Interval) : InBox (e.fitted p t) :=
    append_inBox _ _ (s.box₁ _ (e.admissible p).1) (s.box₂ _ ((e.admissible p).2 t))
  have val (t : Interval) : values (fit p.1 p.2) ⟨t⟩ = e.fitted p t := chartPaths_eval box t
  let A := sampleInverseField s.X s.D s.Y s.jacobianCells fit p.1 p.2
  have inv (i : Fin r) (j : Fin (r+q)) (t : Time) :
      A (i.castAdd q) j t = Fin.addCases (U⁻¹ i) (fun _ => (0:ℝ)) j := by
    change boundedVersion (fun u => (empiricalBlock _ _ _ _
      (fun a t => values (fit a.1 a.2) ⟨t⟩) p u)⁻¹ (i.castAdd q) j) t = _
    have eq (u : Interval) : (empiricalBlock s.X s.D s.Y s.jacobianCells
        (fun a t => values (fit a.1 a.2) ⟨t⟩) p u) = J u := by
      change (fun i j => empiricalCell _ _ _ _ p u (values (fit p.1 p.2) ⟨u⟩)) = _
      rw [val]; rfl
    simp only [eq,entry]
    apply boundedVersion_agrees ⟨_,fun _ => le_rfl⟩
  let scores := fun a (l : Fin p.1) => boundedVersion (fun u =>
    score s.D s.Y (s.scoreCells a) u (values (fit p.1 p.2) ⟨u⟩) (s.X l.val p.2))
  have first (i : Fin r) (l : Fin p.1) (t : Time) :
      scores (i.castAdd q) l t = row i (s.X l.val p.2) := by
    have eq (u : Interval) : score s.D s.Y (s.scoreCells (i.castAdd q)) u
        (values (fit p.1 p.2) ⟨u⟩) = row i := by
      rw [val]
      change observedEntry s.A s.a (chartStage r q (i.castAdd q)) _ s.reg s.D s.Y u (e.fitted p u) = _
      rw [chartStage_left,selection_observed_chart s.A s.a s.selectionOnly]
      simp only [List.map_cons,List.map_nil,firstCoordinates_single,Estimator.fitted,firstCoordinates_append]
      exact observed_selection_threshold _ _ _ _ _ _ u 0 _
    change boundedVersion _ t = _
    simp only [eq]
    apply boundedVersion_agrees ⟨_,fun _ => le_rfl⟩
  intro v i t
  change matrixPathMap (-A) (jointPathSum scores (w p.1) v) (i.castAdd q) t = _
  rw [matrixPathMap_bdd_apply]
  change (∑ j, -(A (i.castAdd q) j t) * jointPathSum scores (w p.1) v j t) = _
  simp only [inv,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,neg_zero,zero_mul,Finset.sum_const_zero,
    add_zero,jointPathSum,pathSum_increment,first,Matrix.mulVec,dotProduct,neg_mul,Finset.sum_neg_distrib]

end DRSelection.IntervalDR
