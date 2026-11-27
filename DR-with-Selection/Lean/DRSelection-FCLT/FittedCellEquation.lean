import SegmentJacobian
import PointwiseScoreFCLT

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.JointScore DRSelection.IntervalPaths DRSelection.GaussianDyadic
open DRSelection.OuterWeak DRSelection.StochasticZ DRSelection.Fit DRSelection.ScoreIncrements
open DRSelection.FCLT.BracketULLN
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

variable {Z W Ω : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]
variable {d r : ℕ} {u : Fin d → ℕ}

omit [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω] in
private theorem sqrt_average (X : ℕ → Ω → Z × W) (f : Z × W → ℝ) (n : ℕ) (w : Ω) :
    Real.sqrt n * average X f n w = (Real.sqrt n)⁻¹ * ∑ i : Fin n, f (X i w) := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h' := Real.sq_sqrt h.le
    rw [DRSelection.FCLT.BracketULLN.average,Fin.sum_univ_eq_sum_range (fun i => f (X i w)) n]
    field_simp [ne_of_gt h,ne_of_gt (Real.sqrt_pos.mpr h)]
    linear_combination (∑ i ∈ Finset.range n, f (X i w)) * h'

/-- An iid vector of empirical three-cell score equations transfers its
joint oracle limit to a uniformly consistent fitted root. The theorem
deduces the uniform Jacobian approximation from the regular cell entries. -/
theorem fitted_cell_equation_fclt
    (μ : ProbabilityMeasure Ω) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X (μ : Measure Ω))
    (law : ∀ i, (μ : Measure Ω).map (X i) = P)
    (D : Set W) (Y : W → ℝ) (data : CellSample (μ : Measure Ω) P X D Y)
    (G : (i : Fin d) → OracleCoordinate (u i) (Z × W) P)
    (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) (marg : OracleMarginals P G ν)
    (c : Fin d → Fin 3 → (Fin r → ℝ) → Z → ℝ)
    (B : Fin d → Fin r → Fin 3 → (Fin r → ℝ) → Z → ℝ)
    (reg : ∀ i j, CellRegular (B i j))
    (truth : Fin r → Path) (fit : ℕ → Ω → Fin r → Path)
    (box : ∀ t, InBox (values truth ⟨t⟩))
    (fitBox : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ t : Interval, InBox (values (fit p.1 p.2) ⟨t⟩))
    (con : TendstoUniformly (fun (p : ℕ × Ω) (t : Interval) => values (fit p.1 p.2) ⟨t⟩)
      (fun t => values truth ⟨t⟩) (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)))
    (eqScore : ∀ i t, (G i).eval t = score D Y (c i) t (values truth ⟨t⟩))
    (center : ∀ i t, (∫ v, (G i).eval t v ∂P) = 0)
    (root : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∀ (t : Interval) i, empiricalCell X D Y (c i) p t (values (fit p.1 p.2) ⟨t⟩) = 0)
    (jac : ∀ p (t : Interval) x, HasFDerivAt (fun y i => empiricalCell X D Y (c i) p t y)
      (matrixPathMap (fun i j => empiricalCell X D Y (B i j) p t x)) x)
    (H : Fin d → Fin r → Path) (hH : ∀ i j (t : Time), H i j t = population P D Y (B i j) t.val (values truth t))
    (K : (Fin d → Path) →L[ℝ] (Fin r → Path)) (inv : Function.LeftInverse K (matrixPathMap H)) :
    let T := fun (n : ℕ) w => Real.sqrt n • (fit n w-truth)
    let νpath := (ν : Measure (Fin d → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed d)
    Tendsto (fun p : ℕ × Ω => T p.1 p.2 + K (ordinaryPaths P G X p.1 p.2))
      (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)) (𝓝 0) ∧
      ∀ g : (Fin r → Path) →ᵇ ℝ,
        Tendsto (fun n => upper μ (fun w => g (T n w))) atTop (𝓝 (∫ z, g (-K z) ∂νpath)) ∧
        Tendsto (fun n => lower μ (fun w => g (T n w))) atTop (𝓝 (∫ z, g (-K z) ∂νpath)) := by
  intro T νpath
  let S := ordinaryPaths P G X
  let target := ν.map (VectorIntervalGrid.vectorEmbed_continuous d).measurable.aemeasurable
  have weak (g : (Fin d → Path) →ᵇ ℝ) := (joint_oracle_hj (μ : Measure Ω) P X mX ind law G ν marg g).1
  obtain ⟨e,pos,lim,close⟩ := segment_matrix_error (μ : Measure Ω) P X D Y data B reg
    (fun t => values truth ⟨t⟩) box (fun p t => values (fit p.1 p.2) ⟨t⟩) fitBox con
  have inc : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ‖(0 : Fin d → Path)-S p.1 p.2-matrixPathMap H (T p.1 p.2)‖ ≤ (r*e p)*‖T p.1 p.2‖ := by
    filter_upwards [close,root] with p hp hroot
    apply pointwise_scaled_score_increment truth (fit p.1 p.2) _ _ (Real.sqrt_nonneg _) (pos p) _ _ H
      (fun t x i => empiricalCell X D Y (c i) p t.val x) (fun t x i j => empiricalCell X D Y (B i j) p t.val x)
    · intro t
      funext i
      change Real.sqrt p.1 * average X (score D Y (c i) t.val (values truth t)) p.1 p.2 =
        (Real.sqrt p.1)⁻¹ * ∑ j : Fin p.1, ((G i).eval t.val (X j p.2) - ∫ z, (G i).eval t.val z ∂P)
      rw [center,sqrt_average,← eqScore]
      simp
    · intro t
      funext i
      change Real.sqrt p.1 * empiricalCell X D Y (c i) p t.val (values (fit p.1 p.2) t) = 0
      rw [hroot,mul_zero]
    · exact fun t x _ => (jac p t.val x).hasFDerivWithinAt
    · intro t x hx i j
      rw [hH]
      exact hp t.val x hx i j
  have rep := (root_representation μ T S (fun _ _ => 0) (fun n w => r*e (n,w)) (matrixPathMap H) K inv
    (fun n w => mul_nonneg (Nat.cast_nonneg r) (pos (n,w))) (by simpa using lim.const_mul (r:ℝ)) (by simpa using (tendsto_const_nhds (x:=(0:ℝ))))
    (hj_norm_outerBounded μ S target weak) inc).2
  exact ⟨rep,fun g => hj_linear_representation μ S T target (-K) weak (by simpa using rep) g⟩

end DRSelection.TwoStep
