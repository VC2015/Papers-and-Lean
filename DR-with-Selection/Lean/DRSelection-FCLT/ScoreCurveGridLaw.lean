import SquareIntegrableGridCLT
import GridCovarianceConsistency
import DyadicReconstruction

open MeasureTheory ProbabilityTheory Filter
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.CLT
open scoped Topology
noncomputable section
namespace DRSelection.ScoreLimit
variable {W : Type*} [MeasurableSpace W]

/-- Center all scores of a single observation at the chosen threshold values. -/
noncomputable def centeredRow (P : Measure W) (S : Interval → W → ℝ) {k : ℕ} (t : Fin k → Interval)
    (w : W) (j : Fin k) : ℝ := S (t j) w - ∫ u, S (t j) u ∂P

theorem measurable_centeredRow (P : Measure W) (S : Interval → W → ℝ)
    (hS : ∀ t, Measurable (S t)) {k : ℕ} (t : Fin k → Interval) :
    Measurable (centeredRow P S t) :=
  measurable_pi_lambda _ fun j => (hS (t j)).sub measurable_const

theorem centeredRow_L2 (P : Measure W) [IsProbabilityMeasure P] (S : Interval → W → ℝ)
    (hS : ∀ t, Measurable (S t)) (hLp : ∀ t, MemLp (S t) 2 P)
    {k : ℕ} (t : Fin k → Interval) (j : Fin k) :
    MemLp (fun x : Fin k → ℝ => x j) 2 (P.map (centeredRow P S t)) := by
  apply (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable
    (measurable_centeredRow P S hS t).aemeasurable).2
  exact (hLp (t j)).sub (memLp_const _)

/-- Finite-dimensional centered Gaussian law with the score covariance. The
construction also covers repeated thresholds and singular covariance matrices. -/
noncomputable def centeredGridLaw (P : Measure W) [IsProbabilityMeasure P] (S : Interval → W → ℝ)
    (hS : ∀ t, Measurable (S t)) (hLp : ∀ t, MemLp (S t) 2 P)
    {k : ℕ} (t : Fin k → Interval) : ProbabilityMeasure (Fin k → ℝ) :=
  populationGaussian (P.map (centeredRow P S t)) (centeredRow_L2 P S hS hLp t)

theorem integral_centered_product (P : Measure W) [IsProbabilityMeasure P]
    (f g : W → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, (f x - ∫ u, f u ∂P) * (g x - ∫ u, g u ∂P) ∂P) =
      (∫ x, f x * g x ∂P) - (∫ u, f u ∂P) * (∫ u, g u ∂P) := by
  let a := ∫ u, f u ∂P
  let b := ∫ u, g u ∂P
  have hF := hf.integrable (by norm_num)
  have hG := hg.integrable (by norm_num)
  have hFG : Integrable (fun x => f x * g x) P := hf.integrable_mul hg
  have expand (x : W) : (f x-a)*(g x-b) = ((f x*g x-f x*b)-a*g x)+a*b := by ring
  change (∫ x, (f x-a)*(g x-b) ∂P) = _
  simp_rw [expand]
  have i1 : Integrable (fun x => f x*g x-f x*b) P := hFG.sub (hF.mul_const b)
  have i2 : Integrable (fun x => f x*g x-f x*b-a*g x) P := i1.sub (hG.const_mul a)
  rw [integral_add i2 (integrable_const (a*b)),
    integral_sub i1 (hG.const_mul a),integral_sub hFG (hF.mul_const b),
    integral_mul_const,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  dsimp [a,b]
  ring

theorem gridMoment_centeredRow (P : Measure W) [IsProbabilityMeasure P] (S : Interval → W → ℝ)
    (hS : ∀ t, Measurable (S t)) (hLp : ∀ t, MemLp (S t) 2 P)
    {k : ℕ} (t : Fin k → Interval) :
    gridMoment (P.map (centeredRow P S t)) = GridConsistency.popCov P (fun j => S (t j)) := by
  funext j l
  change (∫ x, x j * x l ∂P.map (centeredRow P S t)) = _
  rw [integral_map (measurable_centeredRow P S hS t).aemeasurable
    ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable]
  exact integral_centered_product P _ _ (hLp (t j)) (hLp (t l))

private theorem equal_root_laws {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (heq : A = B) :
    gridGaussianLaw hA.sqrt = gridGaussianLaw hB.sqrt := by
  subst B
  rfl

theorem centeredGridLaw_eq (P : Measure W) [IsProbabilityMeasure P] (S : Interval → W → ℝ)
    (hS : ∀ t, Measurable (S t)) (hLp : ∀ t, MemLp (S t) 2 P)
    {k : ℕ} (t : Fin k → Interval)
    (hV : Matrix.PosSemidef (GridConsistency.popCov P (fun j => S (t j)))) :
    (centeredGridLaw P S hS hLp t : Measure _) = gridGaussianLaw hV.sqrt :=
  equal_root_laws _ hV (gridMoment_centeredRow P S hS hLp t)

/-- The population-centered observations converge jointly to the same grid law
that gives the finite-dimensional marginals of the continuous score target. -/
theorem centered_grid_clt {O : Type*} [MeasurableSpace O] (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure W) [IsProbabilityMeasure P] (X : ℕ → O → W) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (S : Interval → W → ℝ)
    (hS : ∀ t, Measurable (S t)) (hLp : ∀ t, MemLp (S t) 2 P)
    {k : ℕ} (t : Fin k → Interval) :
    Tendsto (scaledGridLaw μ (fun i => centeredRow P S t ∘ X i)
      (fun i => (measurable_centeredRow P S hS t).comp (hX i))) atTop
      (𝓝 (centeredGridLaw P S hS hLp t)) := by
  let row := centeredRow P S t
  have hr := measurable_centeredRow P S hS t
  letI : IsProbabilityMeasure (P.map row) := isProbabilityMeasure_map hr.aemeasurable
  have hl (i : ℕ) : μ.map (row ∘ X i) = P.map row := by rw [← Measure.map_map hr (hX i),hlaw i]
  apply iid_grid_clt μ (P.map row) _ _ (hi.comp (fun _ => row) (fun _ => hr)) hl
    (centeredRow_L2 P S hS hLp t)
  intro j
  rw [integral_map hr.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  change (∫ x, S (t j) x - ∫ u, S (t j) u ∂P ∂P) = 0
  rw [integral_sub ((hLp (t j)).integrable (by norm_num)) (integrable_const _)]
  simp

end DRSelection.ScoreLimit
