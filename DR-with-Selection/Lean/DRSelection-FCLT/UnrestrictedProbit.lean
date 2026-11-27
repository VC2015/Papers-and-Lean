import ProbitConcavity
import IntervalSelectionDesign

/-! The compact first-stage maximization used for the interval certificate
also solves the unrestricted probit problem with outer probability tending
to one. The conclusion applies to the chosen maximizer and permits ties. -/
open Set Filter MeasureTheory ProbabilityTheory Classical
open DRSelection.Gaussian DRSelection.GaussianDyadic DRSelection.Fit DRSelection.Model
open DRSelection.StochasticZ DRSelection.FCLT.BracketULLN
open scoped Topology ProbabilityTheory
noncomputable section
namespace DRSelection.Selection
variable {r k : ℕ} {O Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

private theorem predictor_affine (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (i : Fin 3) (z : Vec k) (x y : Vec r) (u v : ℝ) (one : u+v=1) :
    predictor A a i (u • x+v • y,z) = u*predictor A a i (x,z)+v*predictor A a i (y,z) := by
  unfold predictor
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have lin : (∑ l, A i j l*(u • x+v • y) l) =
      u*(∑ l, A i j l*x l)+v*(∑ l, A i j l*y l) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [lin]
  linear_combination -(z j*a i j)*one

omit [MeasurableSpace Z] [MeasurableSpace W] in
private theorem observed_probit (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (t : Interval) (x : Vec r) (z : Z × W) :
    observedEntry A a .selection [] reg D Y t x z =
      Real.log (Phi ((if z.2 ∈ D then (1:ℝ) else -1) * predictor A a 1 (x,reg z.1))) := by
  classical
  by_cases d : z.2 ∈ D
  · by_cases h : Y z.2 ≤ (t:ℝ) <;>
      norm_num [observedEntry,DRSelection.ScoreIncrements.score,d,h,likelihoodEntry,parameterEntry,contribution,logProbability,probability,indices,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  · simp [observedEntry,DRSelection.ScoreIncrements.score,d,likelihoodEntry,parameterEntry,contribution,logProbability,probability,indices,phi_neg]

omit [MeasurableSpace Z] [MeasurableSpace W] in
theorem empirical_probit_concave (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → O → Z × W) (p : ℕ × O) (t : Interval) :
    ConcaveOn ℝ univ (empiricalEntry A a .selection [] reg D Y X p t) := by
  classical
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv one
  have each (z : Z × W) :
      u*observedEntry A a .selection [] reg D Y t x z+v*observedEntry A a .selection [] reg D Y t y z ≤
        observedEntry A a .selection [] reg D Y t (u • x+v • y) z := by
    simp only [observed_probit,predictor_affine A a 1 _ x y u v one]
    let sign := if z.2 ∈ D then (1:ℝ) else -1
    let m := predictor A a 1 (x,reg z.1)
    let n := predictor A a 1 (y,reg z.1)
    have jj := concave_logPhi.2 (mem_univ (sign*m)) (mem_univ (sign*n)) hu hv one
    change _ ≤ Real.log (Phi (sign*(u*m+v*n)))
    rw [show sign*(u*m+v*n) = u*(sign*m)+v*(sign*n) by ring]
    exact jj
  change u*((∑ j ∈ Finset.range p.1, _)/(p.1:ℝ))+v*((∑ j ∈ Finset.range p.1, _)/(p.1:ℝ)) ≤ _
  unfold empiricalEntry DRSelection.FCLT.BracketULLN.average
  rw [← mul_div_assoc,← mul_div_assoc,←add_div,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => each (X j p.2))) (Nat.cast_nonneg _)

omit [MeasurableSpace Z] [MeasurableSpace W] in
/-- Interior compact maximizers of the sample probit solve the unrestricted
likelihood problem. This deterministic implication does not require that the
observed design matrix have full rank. -/
theorem interior_probit_max_global (A : Fin 3 → Fin k → Fin r → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → O → Z × W) (p : ℕ × O) (t : Interval)
    (K : Set (Vec r)) {x : Vec r} (hx : x ∈ interior K)
    (opt : IsMaxOn (empiricalEntry A a .selection [] reg D Y X p t) K x) :
    IsMaxOn (empiricalEntry A a .selection [] reg D Y X p t) univ x :=
  fun _ _ => IsMaxOn.of_isLocalMax_of_convex_univ (opt.isLocalMax (mem_interior_iff_mem_nhds.mp hx))
    (empirical_probit_concave A a reg D Y X p t) _

open DRSelection.IntervalDR
theorem selection_consistent {Ω : Type*} [MeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
    {q : ℕ} (s : Design μ P κ r q k) (e : Estimator s) :
    Tendsto e.selection (outerFilter atTop (fun _ : ℕ => (μ : Measure Ω).toOuterMeasure)) (𝓝 s.π) := by
  obtain ⟨_,_,_,_,_,_,_,con⟩ := gaussian_chart_roots_from_design (μ : Measure Ω) P κ s.X s.D s.Y s.sample s.reg
    s.measurableReg s.support s.compactSupport s.inSupport s.A s.a s.selectionOnly s.π s.θ s.K₁ s.K₂ s.compact₁
    s.box₁ s.interior₁ s.compact₂ s.box₂ s.interior₂ _ s.firstHessian s.correctCells s.identification
    e.selection e.outcome (Eventually.of_forall e.admissible) e.maximizesSelection e.maximizesOutcome
  let t : Interval := ⟨0,by norm_num⟩
  have at₀ := con.tendsto_at t
  have fst : Continuous (firstCoordinates r q) := continuous_pi fun i => continuous_apply (Fin.castAdd q i)
  have hπ := fst.continuousAt.tendsto.comp at₀
  simp only [Function.comp_def,firstCoordinates_append] at hπ
  exact hπ

theorem unrestricted_first_stage {Ω : Type*} [MeasurableSpace Ω]
    {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
    {q : ℕ} (s : Design μ P κ r q k) (e : Estimator s) :
    ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure Ω).toOuterMeasure),
      IsMaxOn (empiricalEntry (selectionDesign r q s.A) s.a .selection [] s.reg s.D s.Y s.X p ⟨0,by norm_num⟩)
        univ (e.selection p) := by
  have hπ := selection_consistent s e
  filter_upwards [hπ.eventually (isOpen_interior.mem_nhds s.interior₁),e.maximizesSelection] with p hp hm
  exact interior_probit_max_global _ _ _ _ _ _ _ _ _ hp hm

end DRSelection.Selection
