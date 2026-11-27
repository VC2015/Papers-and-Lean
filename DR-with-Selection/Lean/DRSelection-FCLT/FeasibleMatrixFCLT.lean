import FittedJointBootstrap
import ConditionalOperator
import GaussianMatrixPath

/-! The estimated nuisance curves and the estimated coefficient field may
use the same observations. The joint Gaussian score law determines the
covariance of their transformed multiplier limit at every pair of times. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.OracleBootstrap DRSelection.VectorIntervalGrid DRSelection.JointScore
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.JointBootstrap

variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {k l : ℕ} {p : Fin k → ℕ}

theorem kernel_of_oracle_marginals (P : Measure S) [IsProbabilityMeasure P]
    (G : (c : Fin k) → OracleCoordinate (p c) S P) (ν : ProbabilityMeasure (Fin k → C(Interval,ℝ)))
    (marg : OracleMarginals P G ν) : GaussianKernelLaw ν (scoreKernel P (fun c => (G c).eval)) := by
  intro j c t
  let ψ := fun q => (G (c q)).eval (t q)
  have mg q : Measurable (ψ q) := (G _).measurable _
  have h2 q : MemLp (ψ q) 2 P := (G _).lp _
  let hV := popCov_psd P ψ mg h2
  exact ⟨hV,(marg _ c t).trans (jointGridLaw_eq P ψ mg h2 hV)⟩

/-- A tight joint Gaussian law shared by the ordinary linearized paths and
the feasible multiplier paths after applying their coefficient matrices. -/
noncomputable def MatrixProcessLimit (μ : Measure O) (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (x : ℕ → O → (c : Fin k) → Interval → Fin (p c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    (w : ∀ n, Fin n → V n → ℝ)
    (A : ℕ → O → Fin l → Fin k → Path) (B : Fin l → Fin k → C(Interval,ℝ)) : Prop :=
    ∃ ν : ProbabilityMeasure (Fin l → C(Interval,ℝ)), IsTightMeasureSet {(ν : Measure (Fin l → C(Interval,ℝ)))} ∧
      GaussianKernelLaw ν (sandwichKernel B (scoreKernel P (fun c => (G c).eval))) ∧
      (∀ test : (Fin l → Path) →ᵇ ℝ,
        let γ := (ν : Measure (Fin l → C(Interval,ℝ))).map (vectorEmbed l)
        let L := matrixPathMap (fun j i => embed (B j i))
        Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun o => test (L (ordinaryPaths P G W n o)))) atTop (𝓝 (∫ z, test z ∂γ)) ∧
        Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun o => test (L (ordinaryPaths P G W n o)))) atTop (𝓝 (∫ z, test z ∂γ))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
        (fun v => matrixPathMap (A n o) (fittedStack G W o (x n o) (box n o) (w n) v))
        ((ν : Measure (Fin l → C(Interval,ℝ))).map (vectorEmbed l)))

/-- The population linearized score and the fully fitted multiplier score
converge to one tight continuous Gaussian law. Its covariance for times
s and t uses the population coefficient matrix at each of those times. -/
theorem common_fitted_matrix_fclts
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (x : ℕ → O → (c : Fin k) → Interval → Fin (p c) → ℝ) (box : ∀ n o c t i, x n o c t i ∈ Icc 0 1)
    (consistent : ∀ c ε, 0 < ε → Tendsto (fun n => μ.real {o | ∃ t i, ε < |x n o c t i-(G c).θ t i|}) atTop (𝓝 0))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (A : ℕ → O → Fin l → Fin k → Path) (B : Fin l → Fin k → C(Interval,ℝ))
    (hAB : VanishesInOuterProbability (fun _ => μ) (fun n o => ‖A n o - fun j i => embed (B j i)‖)) :
    MatrixProcessLimit μ P W G x box Q w A B := by
  unfold MatrixProcessLimit
  obtain ⟨ν,tight,marg,hj,boot⟩ := common_fitted_score_fclts μ P W mw hiid law G x box consistent Q w hw hi hN
  let ν' := ν.map (matrixPathMap B).continuous.measurable.aemeasurable
  let γ := (ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k)
  let L := matrixPathMap (fun j i => embed (B j i))
  have eq : γ.map L = (ν' : Measure (Fin l → C(Interval,ℝ))).map (vectorEmbed l) :=
    matrixPathMap_embedded_law _ B
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_map (vectorEmbed_continuous k).measurable.aemeasurable
  have ker := matrix_gaussian_kernel (ν : Measure (Fin k → C(Interval,ℝ)))
    (scoreKernel P (fun c => (G c).eval)) (kernel_of_oracle_marginals P G ν marg) B
  refine ⟨ν',isTightMeasureSet_singleton,ker,?_,?_⟩
  · intro test
    dsimp only
    rw [←eq,integral_map L.continuous.measurable.aemeasurable test.continuous.aestronglyMeasurable]
    exact hj (test.compContinuous ⟨L,L.continuous⟩)
  · rw [←eq]
    apply conditional_fitted_matrix μ Q γ _ _ boot A _ hAB
    exact fun n o => (measurable_jointPathSum _ (w n) (hw n)).aemeasurable

end DRSelection.JointBootstrap
