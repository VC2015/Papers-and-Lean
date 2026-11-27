import FiniteFittedCLT
import FiniteFittedBootstrap

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.JointScore DRSelection.Bootstrap DRSelection.Fit DRSelection.Model
open DRSelection.StochasticZ DRSelection.OuterWeak
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.FiniteThreshold
variable {d k : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]

/-- At any finite set of outcome thresholds, including atoms, the fitted
stacked score root and its feasible Gaussian multiplier update have the
same signed inverse-Jacobian transform of the joint score Gaussian law. -/
theorem finite_common_fitted_fclts (μ : ProbabilityMeasure O) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X (μ : Measure O)) (law : ∀ i, (μ : Measure O).map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S) (y : Fin d → ℝ) (θ : Vec d) (bx : InBox θ)
    (fit : ℕ × O → Vec d) (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure)) (𝓝 θ))
    (center : ∀ i, (∫ w, row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y θ i w ∂P) = 0)
    (roots : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure),
      sampleScore X D Y A a s dir reg y p.1 p.2 (fit p) = 0)
    (det : (jacobian P D Y A a s dir reg y θ).det ≠ 0)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let ψ := row (D:=D) (Y:=Y) A a s (fun j => [dir j]) reg y θ
    let ν := jointGridLaw P ψ (row_measurable D hD Y hY A a s _ reg mr y θ)
      (row_memLp P D hD Y hY A a s _ reg mr S hS supp y θ bx)
    let H := jacobian P D Y A a s dir reg y θ
    let M := -matrixPathMap (fun i j => H⁻¹ i j)
    let γ := (ν : Measure (Vec d)).map M
    let Z := fun (n : ℕ) o => Real.sqrt n • (fit (n,o)-θ)
    (∀ g : Vec d →ᵇ ℝ,
      Tendsto (fun n => upper μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g z ∂γ)) ∧
      Tendsto (fun n => lower μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g z ∂γ))) ∧
    VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o =>
      lawGap (Q n) (fittedUpdate X D Y A a s dir reg y fit o (w n)) γ) := by
  intro ψ ν H M γ Z
  refine ⟨?_,finite_fitted_bootstrap (μ : Measure O) P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx fit fbox con det Q w hw hi hN⟩
  intro g
  dsimp only [γ]
  rw [integral_map M.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact finite_fitted_clt μ P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx fit fbox con center roots det g

end DRSelection.FiniteThreshold
