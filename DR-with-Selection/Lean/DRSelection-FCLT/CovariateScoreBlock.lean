import CovariateLift
import JointOracleBootstrap

open MeasureTheory
open DRSelection.JointScore DRSelection.JointBootstrap DRSelection.TwoStep DRSelection.IntervalPaths
noncomputable section
namespace DRSelection.ScoreCovariates

theorem ordinary_score_block {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {P : Measure S} [IsProbabilityMeasure P] {d k : ℕ} {e : Fin (d+k) → ℕ}
    (G : (i : Fin d) → OracleCoordinate (e (i.castAdd k)) S P)
    (m : Fin k → S → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P)
    (W : ℕ → O → S) (n : ℕ) (o : O) :
    firstBlock (a:=d) (b:=k) (fun i => ((withMoments (e:=e) G m hm lp) i).empirical W n o) =
    ordinaryPaths P G W n o := by
  funext i
  simp only [firstBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    withMoments,Fin.addCases_left]
  rfl

theorem multiplier_score_block {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {P : Measure S} {d k : ℕ} {e : Fin (d+k) → ℕ}
    (G : (i : Fin d) → OracleCoordinate (e (i.castAdd k)) S P)
    (m : Fin k → S → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P)
    (W : ℕ → O → S) {n : ℕ} (o : O) {V : Type*} (w : Fin n → V → ℝ) (v : V) :
    firstBlock (a:=d) (b:=k) (multiplierPaths P (withMoments (e:=e) G m hm lp) W n o w v) =
    oracleStack G W o w v := by
  funext i
  simp only [firstBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    multiplierPaths,jointPathSum,withMoments,Fin.addCases_left]
  rfl

/-- The empirical covariate block is the normalized sum centered at the
population covariate mean. Its path is constant in the outcome threshold. -/
theorem ordinary_moment_block {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {P : Measure S} [IsProbabilityMeasure P] {d k : ℕ} {e : Fin (d+k) → ℕ}
    (G : (i : Fin d) → OracleCoordinate (e (i.castAdd k)) S P)
    (m : Fin k → S → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P)
    (W : ℕ → O → S) (n : ℕ) (o : O) :
    secondBlock (a:=d) (b:=k) (fun i => ((withMoments (e:=e) G m hm lp) i).empirical W n o) =
      fun j => BoundedContinuousFunction.const Time
        ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (m j (W i.val o) - ∫ s, m j s ∂P)) := by
  funext j
  simp only [secondBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    withMoments,Fin.addCases_right]
  rfl

/-- The multiplier covariate block is the finite centered projection of the
observed covariate values onto the same Gaussian weights as the scores. -/
theorem multiplier_moment_block {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]
    {P : Measure S} {d k : ℕ} {e : Fin (d+k) → ℕ}
    (G : (i : Fin d) → OracleCoordinate (e (i.castAdd k)) S P)
    (m : Fin k → S → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P)
    (W : ℕ → O → S) {n : ℕ} (o : O) {V : Type*} (w : Fin n → V → ℝ) (v : V) :
    secondBlock (a:=d) (b:=k) (multiplierPaths P (withMoments (e:=e) G m hm lp) W n o w v) =
      fun j => BoundedContinuousFunction.const Time
        (FCLT.Chaining.projection (fun i : Fin n => m j (W i.val o)) w v) := by
  funext j
  ext t
  simp only [secondBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    multiplierPaths,jointPathSum,withMoments,Fin.addCases_right,OracleBootstrap.pathSum_projection]
  rfl

end DRSelection.ScoreCovariates
