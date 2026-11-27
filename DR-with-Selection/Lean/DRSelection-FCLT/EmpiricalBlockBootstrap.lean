import TwoStepFeasibleFCLT
import FittedBlockConvergence

/-! The two diagonal blocks are inverted after taking their empirical
means; the cross block is estimated directly. The same fitted parameter
curve enters their three observed-cell functions and the multiplier scores. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.JointScore DRSelection.IntervalPaths DRSelection.Fit
open DRSelection.StochasticZ DRSelection.FCLT.Chaining
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap

variable {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W] {p q d : ℕ}

private theorem popBlock_cont {r s : ℕ} (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (data : CellSample μ P X D Y) (c : BlockCells r s d Z) (rc : ∀ i j, CellRegular (c i j))
    (θ : Interval → Fin d → ℝ) (box : ∀ t, InBox (θ t)) (ct : Continuous θ) :
    Continuous (populationBlock P D Y c θ) := by
  apply continuous_matrix
  intro i j
  exact (population_continuousOn P D data.hD Y data.hY data.M data.hM data.stripMass _ (rc i j)).comp_continuous
    (continuous_id.prodMk ct) (fun t => ⟨mem_univ _,box t⟩)

/-- A population matrix with nonzero determinant everywhere gives a
continuous inverse coefficient curve without a separate continuity input. -/
private theorem invBlock_cont {r : ℕ} (J : Interval → Matrix (Fin r) (Fin r) ℝ)
    (cont : Continuous J) (nd : ∀ t, (J t).det ≠ 0) : Continuous (fun t => (J t)⁻¹) := by
  apply continuous_iff_continuousAt.2
  intro t
  apply ContinuousAt.comp _ (cont.continuousAt)
  apply continuousAt_matrix_inv
  convert continuousAt_inv₀ (nd t) using 1
  exact funext Ring.inverse_eq_inv

private noncomputable def cellBlockMatrixMetric {i j : ℕ} : MetricSpace (Matrix (Fin i) (Fin j) ℝ) :=
  inferInstanceAs (MetricSpace (Fin i → Fin j → ℝ))
attribute [local instance] cellBlockMatrixMetric

/-- The fitted algorithm uses the inverses of the two sample Hessians and
the sample cross Jacobian. Uniform consistency of these coefficient fields
follows from the three-cell functions and the consistently fitted index. -/
theorem empirical_blocks_fclts
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X μ)
    (law : ∀ i, μ.map (X i) = P) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)
    (sH : BlockCells p p d Z) (sC : BlockCells q p d Z) (sK : BlockCells q q d Z)
    (rH : ∀ i j, CellRegular (sH i j)) (rC : ∀ i j, CellRegular (sC i j))
    (rK : ∀ i j, CellRegular (sK i j))
    (θ : Interval → Fin d → ℝ) (box : ∀ t, InBox (θ t)) (ct : Continuous θ)
    (x : ℕ × O → Interval → Fin d → ℝ) (xbox : ∀ a t, InBox (x a t))
    (consistent : TendstoUniformly x θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (nH : ∀ t, (populationBlock P D Y sH θ t).det ≠ 0) (nK : ∀ t, (populationBlock P D Y sK θ t).det ≠ 0)
    (H : Matrix (Fin p) (Fin p) ℝ) (first : ∀ t, (populationBlock P D Y sH θ t)⁻¹ = H)
    (G : Fin (p+q) → OracleCoordinate d (Z × W) P) (trueIndex : ∀ i, (G i).θ = θ)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let h := fun a t => (empiricalBlock X D Y sH x a t)⁻¹
    let c := empiricalBlock X D Y sC x
    let k := fun a t => (empiricalBlock X D Y sK x a t)⁻¹
    (∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ t,
      (empiricalBlock X D Y sH x a t).det ≠ 0 ∧ (empiricalBlock X D Y sK x a t).det ≠ 0) ∧
    (∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ i j t,
      fittedSecondBlock h c k a.1 a.2 i j t = secondBlockAt (h a t.val) (c a t.val) (k a t.val) i j) ∧
    ∃ (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ)),
      (∀ t i j, C i j t = populationBlock P D Y sC θ t i j) ∧
      (∀ t i j, K i j t = (populationBlock P D Y sK θ t)⁻¹ i j) ∧
      SecondStepProcessLimit (p:=p) (q:=q) (j:=fun _ => d) μ P X G (fun n o _ => x (n,o)) (fun n o _ => xbox (n,o)) Q w H C K (fittedSecondBlock h c k) := by
  intro h c k
  obtain ⟨nonsing,hH,hC,hK⟩ := fitted_block_convergence μ P X D Y data sH sC sK rH rC rK θ box ct x
    (Eventually.of_forall xbox) consistent nH nK
  let C (i : Fin q) (j : Fin p) : C(Interval,ℝ) :=
    ⟨fun t => populationBlock P D Y sC θ t i j,(popBlock_cont μ P X D Y data sC rC θ box ct).matrix_elem _ _⟩
  let K (i j : Fin q) : C(Interval,ℝ) :=
    ⟨fun t => (populationBlock P D Y sK θ t)⁻¹ i j,
      (invBlock_cont _ (popBlock_cont μ P X D Y data sK rK θ box ct) nK).matrix_elem _ _⟩
  have hH' : TendstoUniformly h (fun _ => (H : Fin p → Fin p → ℝ)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) := by
    simpa only [first] using hH
  obtain ⟨agrees,lim⟩ := fitted_blocks_fclts (p:=p) (q:=q) (j:=fun _ => d) μ P X mX ind law G (fun n o _ => x (n,o)) (fun n o _ => xbox (n,o))
    (fun i => (trueIndex i).symm ▸ consistent) Q w hw hi hN h c k H C K hH' hC hK
  exact ⟨nonsing,agrees,C,K,fun _ _ _ => rfl,fun _ _ _ => rfl,lim⟩

end DRSelection.JointBootstrap
