import SampleJacobianExpansion
import JointOracleHJ

open MeasureTheory Filter Set ProbabilityTheory
open DRSelection.OuterWeak DRSelection.StochasticZ DRSelection.GaussianDyadic
open DRSelection.IntervalPaths DRSelection.JointScore
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoStep

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A fitted root of a sample equation inherits the limit of its score.
The sample Jacobian need only approximate the population Jacobian on the
random segment joining the fit to the true parameter. -/
theorem fitted_equation_hj (P : ProbabilityMeasure Ω) (ν : ProbabilityMeasure F)
    (q : ℕ → Ω → E → F) (fit : ℕ → Ω → E) (truth : E) (S : ℕ → Ω → F)
    (J : E →L[ℝ] F) (K : F →L[ℝ] E) (left : Function.LeftInverse K J)
    (e : ℕ → Ω → ℝ) (pos : ∀ n w, 0 ≤ e n w)
    (herr : Tendsto (fun p : ℕ × Ω => e p.1 p.2)
      (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0))
    (score : ∀ (n : ℕ) w, Real.sqrt n • q n w truth = S n w)
    (res : Tendsto (fun p : ℕ × Ω => ‖Real.sqrt p.1 • q p.1 p.2 (fit p.1 p.2)‖)
      (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0))
    (der : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure),
      ∃ df : E → E →L[ℝ] F, ∀ x ∈ segment ℝ truth (fit p.1 p.2),
        HasFDerivWithinAt (q p.1 p.2) (df x) (segment ℝ truth (fit p.1 p.2)) x ∧ ‖df x-J‖ ≤ e p.1 p.2)
    (weak : ∀ g : F →ᵇ ℝ, Tendsto (fun n => upper P (fun w => g (S n w)))
      atTop (𝓝 (∫ z, g z ∂(ν : Measure F)))) :
    let Z := fun (n : ℕ) (w : Ω) => Real.sqrt n • (fit n w - truth)
    Tendsto (fun p : ℕ × Ω => Z p.1 p.2 + K (S p.1 p.2))
      (outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure)) (𝓝 0) ∧
    ∀ g : E →ᵇ ℝ,
      Tendsto (fun n => upper P (fun w => g (Z n w))) atTop (𝓝 (∫ z, g (-K z) ∂(ν : Measure F))) ∧
      Tendsto (fun n => lower P (fun w => g (Z n w))) atTop (𝓝 (∫ z, g (-K z) ∂(ν : Measure F))) := by
  intro Z
  let R := fun (n : ℕ) (w : Ω) => Real.sqrt n • q n w (fit n w)
  have inc : ∀ᶠ p : ℕ × Ω in outerFilter atTop (fun _ => (P : Measure Ω).toOuterMeasure),
      ‖R p.1 p.2 - S p.1 p.2 - J (Z p.1 p.2)‖ ≤ e p.1 p.2 * ‖Z p.1 p.2‖ := by
    filter_upwards [der] with p hp
    obtain ⟨df,h⟩ := hp
    rw [← score]
    exact scaled_score_increment _ _ _ J df _ _ (Real.sqrt_nonneg _)
      (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
  have rep := (root_representation P Z S R e J K left pos herr res
    (hj_norm_outerBounded P S ν weak) inc).2
  refine ⟨rep,fun g => ?_⟩
  exact hj_linear_representation P S Z ν (-K) weak (by simpa using rep) g

/-- Specialization to the finite vector of interval-indexed selection scores.
The same continuous Gaussian law can also serve as the multiplier target. -/
theorem joint_score_fitted_equation_hj {Samp : Type*} [MeasurableSpace Samp]
    {d : ℕ} {p : Fin d → ℕ} (μ : ProbabilityMeasure Ω) (P : Measure Samp) [IsProbabilityMeasure P]
    (W : ℕ → Ω → Samp) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W (μ : Measure Ω))
    (law : ∀ i, (μ : Measure Ω).map (W i)=P) (G : (c : Fin d) → OracleCoordinate (p c) Samp P)
    (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) (marg : OracleMarginals P G ν)
    (q : ℕ → Ω → E → (Fin d → Path)) (fit : ℕ → Ω → E) (truth : E)
    (J : E →L[ℝ] (Fin d → Path)) (K : (Fin d → Path) →L[ℝ] E) (left : Function.LeftInverse K J)
    (e : ℕ → Ω → ℝ) (pos : ∀ n w, 0 ≤ e n w)
    (herr : Tendsto (fun v : ℕ × Ω => e v.1 v.2)
      (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)) (𝓝 0))
    (score : ∀ (n : ℕ) w, Real.sqrt n • q n w truth = ordinaryPaths P G W n w)
    (res : Tendsto (fun v : ℕ × Ω => ‖Real.sqrt v.1 • q v.1 v.2 (fit v.1 v.2)‖)
      (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)) (𝓝 0))
    (der : ∀ᶠ v : ℕ × Ω in outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure),
      ∃ df : E → E →L[ℝ] (Fin d → Path), ∀ x ∈ segment ℝ truth (fit v.1 v.2),
        HasFDerivWithinAt (q v.1 v.2) (df x) (segment ℝ truth (fit v.1 v.2)) x ∧ ‖df x-J‖ ≤ e v.1 v.2) :
    let Z := fun (n : ℕ) (w : Ω) => Real.sqrt n • (fit n w - truth)
    let νpath := (ν : Measure (Fin d → C(Interval,ℝ))).map (VectorIntervalGrid.vectorEmbed d)
    Tendsto (fun v : ℕ × Ω => Z v.1 v.2 + K (ordinaryPaths P G W v.1 v.2))
      (outerFilter atTop (fun _ => (μ : Measure Ω).toOuterMeasure)) (𝓝 0) ∧
    ∀ g : E →ᵇ ℝ,
      Tendsto (fun n => upper μ (fun w => g (Z n w))) atTop (𝓝 (∫ z, g (-K z) ∂νpath)) ∧
      Tendsto (fun n => lower μ (fun w => g (Z n w))) atTop (𝓝 (∫ z, g (-K z) ∂νpath)) := by
  let target := ν.map (VectorIntervalGrid.vectorEmbed_continuous d).measurable.aemeasurable
  exact fitted_equation_hj μ target q fit truth _ J K left e pos herr score res der
    (fun g => (joint_oracle_hj (μ : Measure Ω) P W mW ind law G ν marg g).1)

end DRSelection.TwoStep
