import FittedBlockFields

open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.OracleBootstrap DRSelection.VectorIntervalGrid DRSelection.JointScore
open DRSelection.StochasticZ DRSelection.FCLT.Chaining
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap

variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {p q : ℕ} {j : Fin (p+q) → ℕ}

theorem index_outer_consistency {r : ℕ} (μ : Measure O) [IsProbabilityMeasure μ]
    (x : ℕ × O → Interval → Fin r → ℝ) (θ : Interval → Fin r → ℝ)
    (h : TendstoUniformly x θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    ∀ ε > (0:ℝ), Tendsto (fun n => μ.real {o | ∃ t i, ε < |x (n,o) t i - θ t i|}) atTop (𝓝 0) := by
  intro ε hε
  have good : ∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure),
      ¬ ∃ t i, ε < |x a t i - θ t i| := by
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with a ha
    rintro ⟨t,i,ex⟩
    have d := (dist_le_pi_dist _ _ i).trans_lt (ha t)
    rw [Real.dist_eq,abs_sub_comm] at d
    exact (not_lt_of_ge d.le) ex
  simpa only [not_not] using outer_bad_zero μ (fun n o => ¬∃ t i, ε < |x (n,o) t i-θ t i|) good

/-- The common distributional conclusion for the linearized second-stage
score and the shared-weight algorithm using estimated Hessian fields. -/
noncomputable def SecondStepProcessLimit (μ : Measure O) (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (G : (c : Fin (p+q)) → OracleCoordinate (j c) S P)
    (x : ℕ → O → (c : Fin (p+q)) → Interval → Fin (j c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    (w : ∀ n, Fin n → V n → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (A : ℕ → O → Fin q → Fin (p+q) → Path) : Prop :=
  MatrixProcessLimit (k:=p+q) (l:=q) (p:=j) μ P W G x box Q w A (secondStepCoefficients H C K)

set_option maxHeartbeats 500000 in
/-- Uniform convergence of the two fitted inverse Hessians and fitted
cross Jacobian yields the full joint feasible second-step multiplier law.
The field agrees pointwise with the fitted matrix product on events with
outer probability tending to one. -/
theorem fitted_blocks_fclts
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin (p+q)) → OracleCoordinate (j c) S P)
    (x : ℕ → O → (c : Fin (p+q)) → Interval → Fin (j c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    (consistent : ∀ c, TendstoUniformly (fun (a : ℕ × O) => x a.1 a.2 c) (G c).θ
      (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (h : ℕ × O → Interval → Fin p → Fin p → ℝ) (c : ℕ × O → Interval → Fin q → Fin p → ℝ)
    (k : ℕ × O → Interval → Fin q → Fin q → ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (C : Fin q → Fin p → C(Interval,ℝ)) (K : Fin q → Fin q → C(Interval,ℝ))
    (hh : TendstoUniformly h (fun _ => (H : Fin p → Fin p → ℝ)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (hc : TendstoUniformly c (fun t i l => C i l t) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (hk : TendstoUniformly k (fun t i l => K i l t) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure))) :
    (∀ᶠ a : ℕ × O in outerFilter atTop (fun _ => μ.toOuterMeasure), ∀ i l t,
      fittedSecondBlock h c k a.1 a.2 i l t = secondBlockAt (h a t.val) (c a t.val) (k a t.val) i l) ∧
    SecondStepProcessLimit (p:=p) (q:=q) (j:=j) μ P W G x box Q w H C K (fittedSecondBlock h c k) := by
  obtain ⟨agrees,hAB⟩ := fittedSecondBlock_consistent μ h c k H C K hh hc hk
  refine ⟨agrees,?_⟩
  unfold SecondStepProcessLimit
  have hcFit (b : Fin (p+q)) : ∀ ε > (0:ℝ), Tendsto (fun n =>
      μ.real {o | ∃ t i, ε < |x n o b t i-(G b).θ t i|}) atTop (𝓝 0) :=
    index_outer_consistency (r:=j b) μ (fun a => x a.1 a.2 b) (G b).θ (consistent b)
  have res := common_fitted_matrix_fclts (k:=p+q) (l:=q) (p:=j) μ P W mw hiid law G x box
    hcFit Q w hw hi hN (fittedSecondBlock h c k) (secondStepCoefficients H C K) hAB
  exact res

end DRSelection.JointBootstrap
