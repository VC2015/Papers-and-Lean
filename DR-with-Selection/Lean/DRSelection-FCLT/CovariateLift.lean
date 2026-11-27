import PointwisePathInverse
import CommonCovariateFCLT

open MeasureTheory
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.JointScore DRSelection.TwoStep
open scoped BoundedContinuousFunction
noncomputable section
namespace DRSelection.ScoreCovariates
set_option maxHeartbeats 1500000

/-- Adjoin a finite list of square-integrable covariate functions to the
score coordinates. Every coordinate uses the same observation. -/
noncomputable def withMoments {S : Type*} [MeasurableSpace S] {P : Measure S} {d k : ℕ} {e : Fin (d+k) → ℕ}
    (scores : (i : Fin d) → OracleCoordinate (e (i.castAdd k)) S P)
    (m : Fin k → S → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P) :
    (i : Fin (d+k)) → Coordinate (e i) S P :=
  Fin.addCases (fun i => .score (scores i)) (fun j => .moment (m j) (hm j) (lp j))

/-- Extend a parameter operator to the joint statistic by retaining each
covariate coordinate. -/
noncomputable def liftWithMoments {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] {d q : ℕ}
    (A : (Fin d → R) →L[ℝ] (Fin q → R)) (k : ℕ) :
    (Fin (d+k) → R) →L[ℝ] (Fin (q+k) → R) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp (A.comp firstBlock))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd d j)))

theorem liftWithMoments_apply {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] {d q : ℕ}
    (A : (Fin d → R) →L[ℝ] (Fin q → R)) (k : ℕ) (x : Fin (d+k) → R) :
    liftWithMoments A k x = Fin.append (A (firstBlock x)) (secondBlock x) := by
  funext i
  cases i using Fin.addCases <;> simp [liftWithMoments,firstBlock,secondBlock]

theorem liftWithMoments_embed {d q k : ℕ} (H : Fin q → Fin d → C(Interval,ℝ))
    (x : Fin (d+k) → C(Interval,ℝ)) :
    liftWithMoments (embeddedMatrixOp H) k (vectorEmbed (d+k) x) =
      vectorEmbed (q+k) (liftWithMoments (matrixPathMap H) k x) := by
  rw [liftWithMoments_apply,liftWithMoments_apply]
  funext i
  cases i using Fin.addCases with
  | left a =>
    simp only [vectorEmbed,Fin.append_left]
    exact congrFun (matrixPathMap_embed H (firstBlock x)) a
  | right b => simp only [vectorEmbed,Fin.append_right]; rfl

theorem append_same_dist {R : Type*} [PseudoMetricSpace R] {q k : ℕ} (a b : Fin q → R) (m : Fin k → R) :
    dist (Fin.append a m) (Fin.append b m) = dist a b := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    cases i using Fin.addCases with
    | left j => simpa using dist_le_pi_dist a b j
    | right j => simpa using (dist_nonneg : 0 ≤ dist a b)
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    simpa using dist_le_pi_dist (Fin.append a m) (Fin.append b m) (i.castAdd k)

end DRSelection.ScoreCovariates
