import CellEquationDraw
import TwoStepFeasibleFCLT

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.JointScore DRSelection.Bootstrap
open DRSelection.FCLT.Brackets DRSelection.TwoStep DRSelection.ScoreIncrements DRSelection.Fit
open DRSelection.StochasticZ DRSelection.VectorIntervalGrid
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap
variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W] {d : ℕ}

private noncomputable def equationMatrixMetric {j l : ℕ} : MetricSpace (Matrix (Fin j) (Fin l) ℝ) :=
  inferInstanceAs (MetricSpace (Fin j → Fin l → ℝ))
attribute [local instance] equationMatrixMetric

/-- Inverting the fitted Jacobian preserves uniform consistency, and its
bounded representative agrees with the numerical inverse simultaneously
at all thresholds outside an asymptotically negligible data event. -/
theorem sampleInverseField_consistency
    (μ : ProbabilityMeasure Ω) (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → Ω → Z × W)
    (D : Set W) (Y : W → ℝ) (data : CellSample (μ : Measure Ω) P X D Y) (B : BlockCells d d d Z)
    (reg : ∀ i j, CellRegular (B i j)) (truth : Fin d → Path) (fit : ℕ → Ω → Fin d → Path)
    (box : ∀ t, InBox (values truth ⟨t⟩)) (ct : Continuous (fun t : Interval => values truth ⟨t⟩))
    (fitBox : ∀ n o t, InBox (values (fit n o) ⟨t⟩))
    (con : TendstoUniformly (fun (p : ℕ × Ω) (t : Interval) => values (fit p.1 p.2) ⟨t⟩)
      (fun t => values truth ⟨t⟩) (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)))
    (H : Fin d → Fin d → C(Interval,ℝ))
    (hH : ∀ i j t, H i j t = population P D Y (B i j) t (values truth ⟨t⟩))
    (hn : ∀ t, (pathMatrix H t).det ≠ 0) :
    let A : ℕ × Ω → Interval → Matrix (Fin d) (Fin d) ℝ := empiricalBlock X D Y B (fun a s => values (fit a.1 a.2) ⟨s⟩)
    (∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure), ∀ t,
      Matrix.det (A p t) ≠ 0 ∧ ∀ i j, sampleInverseField X D Y B fit p.1 p.2 i j ⟨t⟩ = (A p t)⁻¹ i j) ∧
    VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o =>
      ‖sampleInverseField X D Y B fit n o - fun i j => embed (inversePathField H hn i j)‖) := by
  intro A
  have pop (t : Interval) : (fun i j => population P D Y (B i j) t (values truth ⟨t⟩)) = pathMatrix H t :=
    funext fun i => funext fun j => (hH i j t).symm
  obtain ⟨good,hINV⟩ := fitted_hessian_inverse (μ : Measure Ω) P X D Y data B reg
    (fun t => values truth ⟨t⟩) box ct (fun p t => values (fit p.1 p.2) ⟨t⟩)
    (Eventually.of_forall (fun p => fitBox p.1 p.2)) con (fun t => by rw [pop]; exact hn t)
  have unif : TendstoUniformly (fun p t i j => (A p t)⁻¹ i j)
      (fun t i j => inversePathField H hn i j t) (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)) := by
    change TendstoUniformly (fun p t => (A p t)⁻¹) (fun t => (pathMatrix H t)⁻¹) _
    simpa only [pop] using hINV
  obtain ⟨ag,cons⟩ := field_outer_consistency (μ : Measure Ω) (fun p t i j => (A p t)⁻¹ i j) (inversePathField H hn) unif
  refine ⟨?_,cons⟩
  filter_upwards [good,ag] with a ha hb t
  exact ⟨ha t,fun i j => hb i j ⟨t⟩⟩

/-- The fitted root of a square system of observed-cell equations and
the feasible Gaussian multiplier update have one joint Gaussian limit
on bounded paths. Both use the full Jacobian, including all cross blocks. -/
theorem common_cell_equation_fclts
    (μ : ProbabilityMeasure Ω) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X (μ : Measure Ω))
    (law : ∀ i, (μ : Measure Ω).map (X i) = P)
    (D : Set W) (Y : W → ℝ) (data : CellSample (μ : Measure Ω) P X D Y)
    (G : Fin d → OracleCoordinate d (Z × W) P)
    (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) (marg : OracleMarginals P G ν)
    (c : Fin d → Fin 3 → (Fin d → ℝ) → Z → ℝ) (B : BlockCells d d d Z)
    (reg : ∀ i j, CellRegular (B i j)) (truth : Fin d → Path) (fit : ℕ → Ω → Fin d → Path)
    (box : ∀ t, InBox (values truth ⟨t⟩)) (ct : Continuous (fun t : Interval => values truth ⟨t⟩))
    (fitBox : ∀ n o t, InBox (values (fit n o) ⟨t⟩))
    (con : TendstoUniformly (fun (p : ℕ × Ω) (t : Interval) => values (fit p.1 p.2) ⟨t⟩)
      (fun t => values truth ⟨t⟩) (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)))
    (trueIndex : ∀ i, (G i).θ = fun t => values truth ⟨t⟩)
    (row : ∀ i (t : Interval) x, InBox x →
      marked ((G i).a x) ((G i).b x) (G i).D (G i).Y t.val = score D Y (c i) t x)
    (center : ∀ i t, (∫ v, (G i).eval t v ∂P) = 0)
    (root : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ (t : Interval) i, empiricalCell X D Y (c i) p t (values (fit p.1 p.2) ⟨t⟩) = 0)
    (jac : ∀ p (t : Interval) x, HasFDerivAt (fun y i => empiricalCell X D Y (c i) p t y)
      (matrixPathMap (fun i j => empiricalCell X D Y (B i j) p t x)) x)
    (H : Fin d → Fin d → C(Interval,ℝ))
    (hH : ∀ i j t, H i j t = population P D Y (B i j) t (values truth ⟨t⟩))
    (hn : ∀ t, (pathMatrix H t).det ≠ 0)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    CommonEquationLaw (μ : Measure Ω) Q (fun n o => Real.sqrt n • (fit n o-truth))
      (fun n o => cellEquationDraw X D Y c B fit o (w n)) (equationTarget ν H hn) := by
  let K := inversePathField H hn
  let Kb := fun i j => embed (K i j)
  let A := sampleInverseField X D Y B fit
  let L := embeddedMatrixOp K
  let γ := (ν : Measure (Fin d → C(Interval,ℝ))).map (vectorEmbed d)
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_map (vectorEmbed_continuous d).measurable.aemeasurable
  have agree (i : Fin d) (t : Interval) : (G i).eval t = score D Y (c i) t (values truth ⟨t⟩) := by
    unfold OracleCoordinate.eval
    rw [trueIndex]
    exact row i t _ (box t)
  constructor
  · intro test
    have hj := (fitted_cell_equation_fclt μ P X mX ind law D Y data G ν marg c B reg truth fit box
      (Eventually.of_forall (fun p => fitBox p.1 p.2)) con agree center root jac
      (fun i j => embed (H i j)) (fun i j t => hH i j t.val) L (matrixPathMap_inverse_left H hn)).2 test
    unfold equationTarget
    rw [integral_map (-L).continuous.measurable.aemeasurable test.continuous.aestronglyMeasurable]
    exact hj
  · have scoreCon (i : Fin d) := index_outer_consistency (μ : Measure Ω)
      (fun (p : ℕ × Ω) t => values (fit p.1 p.2) ⟨t⟩) (fun t => values truth ⟨t⟩) con
    let xf := fun (n : ℕ) (o : Ω) (_ : Fin d) (t : Interval) => values (fit n o) ⟨t⟩
    let bfit := fun n o (_ : Fin d) => fitBox n o
    let Zfit (n : ℕ) (o : Ω) := fittedStack G X o (xf n o) (bfit n o) (w n)
    have weak := fitted_bootstrap_of_marginals (μ : Measure Ω) P X mX ind law G xf bfit
      (fun i => (trueIndex i).symm ▸ scoreCon i) Q w hw hi hN ν marg
    have hA : VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => ‖-A n o - (-Kb)‖) := by
      simpa only [neg_sub_neg,norm_sub_rev] using
        (sampleInverseField_consistency μ P X D Y data B reg truth fit box ct fitBox con H hH hn).2
    have transfer := conditional_fitted_matrix (μ : Measure Ω) Q γ Zfit
      (fun n o => (measurable_jointPathSum _ (w n) (hw n)).aemeasurable) weak (fun n o => -A n o) (-Kb) hA
    have signed : matrixPathMap (-Kb) = -L := matrixPathMap_neg Kb
    rw [signed] at transfer
    simpa only [cellEquationDraw_eq X D Y c B G fit fitBox row] using transfer


/-- The common root and bootstrap law is supported on continuous paths
and has the sandwich covariance of the full inverse score Jacobian. -/
theorem equationTarget_gaussian {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : Fin d → OracleCoordinate d S P) (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)))
    (marg : OracleMarginals P G ν) (H : Fin d → Fin d → C(Interval,ℝ)) (hn : ∀ t, (pathMatrix H t).det ≠ 0) :
    let K := inversePathField H hn
    let law := (ν : Measure (Fin d → C(Interval,ℝ))).map (matrixPathMap (-K))
    IsTightMeasureSet {law} ∧ GaussianKernelLaw law (sandwichKernel (-K) (scoreKernel P (fun i => (G i).eval))) ∧
      equationTarget ν H hn = law.map (vectorEmbed d) := by
  intro K law
  letI : IsProbabilityMeasure law := isProbabilityMeasure_map (matrixPathMap (-K)).continuous.measurable.aemeasurable
  refine ⟨isTightMeasureSet_singleton,matrix_gaussian_kernel _ _ (kernel_of_oracle_marginals P G ν marg) (-K),?_⟩
  have h : embeddedMatrixOp (-K) = -embeddedMatrixOp K := by
    unfold embeddedMatrixOp
    have he : (fun i j => embed ((-K) i j)) = -(fun i j => embed (K i j)) := by
      funext i j
      ext t
      rfl
    rw [he,matrixPathMap_neg]
  unfold equationTarget
  change (Measure.map _ _).map (-embeddedMatrixOp K) = _
  rw [←h]
  exact matrixPathMap_embedded_law _ (-K)

end DRSelection.JointBootstrap
