import FiniteScoreMultiplier
import FiniteFitMatrix

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.JointScore DRSelection.Inference DRSelection.Bootstrap DRSelection.JointBootstrap
open DRSelection.Fit DRSelection.Model DRSelection.ScoreIncrements DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.FiniteThreshold
variable {d k : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]

/-- The finite-grid feasible score update uses the negative sample inverse
Jacobian and the centered multiplier vector at the same estimate. -/
noncomputable def fittedUpdate (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (y : Fin d → ℝ)
    (fit : ℕ × O → Vec d) {n : ℕ} (o : O) {V : Type*} (w : Fin n → V → ℝ) (v : V) : Vec d :=
  -(matrixPathMap (fun i j => (sampleJacobian X D Y A a s dir reg y (n,o) (fit (n,o)))⁻¹ i j)
    (finiteScoreDraw X (row (D:=D) (Y:=Y) A a s (fun i => [dir i]) reg y) (fit (n,o)) o w v))

/-- The feasible finite-grid multiplier update converges to the signed
inverse-Jacobian image of the full Gaussian score vector. Arbitrary atoms,
including mass at an evaluation threshold, are allowed. -/
theorem finite_fitted_bootstrap (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (y : Fin d → ℝ) (θ : Vec d) (bx : InBox θ) (fit : ℕ × O → Vec d)
    (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ))
    (det : (jacobian P D Y A a s dir reg y θ).det ≠ 0)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let ψ := row (D:=D) (Y:=Y) A a s (fun i => [dir i]) reg y
    let ν := jointGridLaw P (ψ θ) (row_measurable D hD Y hY A a s _ reg mr y θ)
      (row_memLp P D hD Y hY A a s _ reg mr S hS supp y θ bx)
    let H := jacobian P D Y A a s dir reg y θ
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (fittedUpdate X D Y A a s dir reg y fit o (w n))
      ((ν : Measure (Vec d)).map (-matrixPathMap (fun i j => H⁻¹ i j)))) := by
  intro ψ ν H
  let m := row_measurable D hD Y hY A a s (fun i => [dir i]) reg mr y θ
  let lp := row_memLp P D hD Y hY A a s (fun i => [dir i]) reg mr S hS supp y θ bx
  let rc (i : Fin d) := regular_likelihood_entries (A i) (a i) (s i) [dir i] reg mr S hS supp
  have bd (i : Fin d) (x : Vec d) (hx : InBox x) (z : Z × W) : |ψ x i z| ≤ (rc i).B := by
    change |observedEntry (A i) (a i) (s i) [dir i] reg D Y (y i) x z| ≤ _
    unfold observedEntry score
    split_ifs <;> exact (rc i).bounded _ x hx z.1
  have lip (i : Fin d) (x : Vec d) (hx : InBox x) (z : Z × W) : |ψ x i z-ψ θ i z| ≤ (rc i).L * dist x θ :=
    fixed_cell_lipschitz D Y _ (rc i) (y i) x θ hx bx z
  let Zfit (n : ℕ) (o : O) := finiteScoreDraw X ψ (fit (n,o)) o (w n)
  have weak := finite_fitted_score_limit μ P X mx ind law {x | InBox x} θ bx fit fbox con ψ m lp
    (fun i => (rc i).B) (fun i => (rc i).L) (fun i => (rc i).hB) (fun i => (rc i).hL) bd lip Q w hw hi hN
  let J (p : ℕ × O) := (sampleJacobian X D Y A a s dir reg y p (fit p))⁻¹
  have inv := finite_matrix_fit_inverse μ P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx fit fbox con det
  have Jcon : Tendsto (fun p => (fun i j => J p i j)) (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 (fun i j => H⁻¹ i j)) := inv
  have e : VanishesInOuterProbability (fun _ => μ) (fun n o => ‖-matrixPathMap (fun i j => J (n,o) i j) - (-matrixPathMap (fun i j => H⁻¹ i j))‖) := by
    intro ε hε
    have hp : (0:ℝ) < d+1 := by positivity
    have good : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), ¬ ε < ‖-matrixPathMap (fun i j => J p i j) - (-matrixPathMap (fun i j => H⁻¹ i j))‖ := by
      filter_upwards [Metric.tendsto_nhds.mp Jcon (ε/(d+1)) (div_pos hε hp)] with p hp'
      rw [neg_sub_neg,norm_sub_rev]
      apply not_lt_of_ge
      apply (matrixPathMap_sub_bound (fun i j => J p i j) (fun i j => H⁻¹ i j)).trans
      rw [dist_eq_norm] at hp'
      have le := (lt_div_iff₀ hp).mp hp'
      have nn := norm_nonneg (fun i j => J p i j-H⁻¹ i j)
      change (d:ℝ)*‖fun i j => J p i j-H⁻¹ i j‖ ≤ ε
      change ‖fun i j => J p i j-H⁻¹ i j‖*((d:ℝ)+1) < ε at le
      linarith
    simpa only [not_not] using DRSelection.FCLT.Chaining.outer_bad_zero μ
      (fun n o => ¬ε < ‖-matrixPathMap (fun i j => J (n,o) i j) - (-matrixPathMap (fun i j => H⁻¹ i j))‖) good
  exact conditional_fitted_operator μ Q (ν : Measure (Vec d)) Zfit
    (fun n o => (measurable_finiteScoreDraw X ψ (fit (n,o)) o (w n) (hw n)).aemeasurable) weak
    (fun n o => -matrixPathMap (fun i j => J (n,o) i j)) (-matrixPathMap (fun i j => H⁻¹ i j)) e

end DRSelection.FiniteThreshold
