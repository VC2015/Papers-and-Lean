import MeasurableCellMomentDraw
import IntervalInference

/-! An interval can index infinitely many covariate moments on the same rows
as the two likelihood scores. A uniform Lipschitz bound in the index gives
the required ordinary and Gaussian multiplier oscillation estimates. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.FCLT.Brackets DRSelection.GaussianDyadic DRSelection.JointScore
open DRSelection.ScoreCovariates DRSelection.IntervalPaths DRSelection.JointBootstrap DRSelection.TwoStep
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

/-- Only values on the normalized threshold interval enter the statistic. -/
structure CovariateCurve (Z : Type*) [MeasurableSpace Z] where
  value : ℝ → Z → ℝ
  measurable : ∀ t, Measurable (value t)
  envelope : ℝ
  bound : ∀ t : Interval, ∀ z, |value t z| ≤ envelope
  constant : ℝ
  nonneg : 0 ≤ constant
  lipschitz : ∀ s t : Interval, ∀ z, |value s z-value t z| ≤ constant*|s.val-t.val|

namespace CovariateCurve
variable {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]

/-- A smooth covariate coordinate has no threshold jump. Its empirical and
multiplier laws therefore follow from the same chaining proof as the scores. -/
noncomputable def oracle (g : CovariateCurve Z) (P : Measure S) (z : S → Z) (mz : Measurable z) :
    OracleCoordinate 1 S P where
  θ := fun t _ => t.val
  box := fun t _ => t.property
  T := 1
  curve := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (dist_pi_le_iff (by positivity)).2
    intro _
    simp [Subtype.dist_eq]
  a := fun x w => g.value (x 0) (z w)
  b := fun _ _ => 0
  D := ∅
  Y := fun _ => 0
  hD := MeasurableSet.empty
  hY := measurable_const
  meas := fun x => ⟨(g.measurable (x 0)).comp mz,measurable_const⟩
  L := g.constant
  B := 0
  M := 0
  hL := g.nonneg
  hB := le_rfl
  hM := le_rfl
  lip := by
    intro x y hx hy e he hxy w
    exact ⟨(g.lipschitz ⟨x 0,hx 0⟩ ⟨y 0,hy 0⟩ (z w)).trans
      (mul_le_mul_of_nonneg_left (hxy 0) g.nonneg), by simpa using mul_nonneg g.nonneg he⟩
  jump := by simp
  stripBound := by simp [strip]
  K := g.envelope
  bound := fun t w => by simpa [marked] using g.bound t (z w)

@[simp] theorem oracle_eval (g : CovariateCurve Z) (P : Measure S) (z : S → Z) (mz : Measurable z)
    (t : Interval) (w : S) : (g.oracle P z mz).eval t w = g.value t (z w) := by
  simp [oracle,OracleCoordinate.eval,marked]

end CovariateCurve

variable {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z] {d l : ℕ} {P : Measure S}

/-- Each process coordinate keeps its own parameter dimension. -/
def curveStack (scores : Fin d → OracleCoordinate d S P)
    (m : Fin l → CovariateCurve Z) (z : S → Z) (mz : Measurable z) :
    Fin (d+l) → Σ p : ℕ, Coordinate p S P :=
  Fin.append (fun i => ⟨d,.score (scores i)⟩) (fun j => ⟨1,.score ((m j).oracle P z mz)⟩)

@[simp] theorem curveStack_left (scores : Fin d → OracleCoordinate d S P) (m : Fin l → CovariateCurve Z)
    (z : S → Z) (mz : Measurable z) (i : Fin d) :
    curveStack scores m z mz (i.castAdd l) = ⟨d, Coordinate.score (scores i)⟩ :=
  Fin.append_left _ _ i

@[simp] theorem curveStack_right (scores : Fin d → OracleCoordinate d S P) (m : Fin l → CovariateCurve Z)
    (z : S → Z) (mz : Measurable z) (j : Fin l) :
    curveStack scores m z mz (Fin.natAdd d j) = ⟨1, Coordinate.score ((m j).oracle P z mz)⟩ :=
  Fin.append_right _ _ j

theorem curveStack_score_empirical {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    (scores : Fin d → OracleCoordinate d S P) (m : Fin l → CovariateCurve Z)
    (z : S → Z) (mz : Measurable z) (W : ℕ → O → S) (n : ℕ) (o : O) :
    firstBlock (a:=d) (b:=l) (fun i => (curveStack scores m z mz i).2.empirical W n o) =
      ordinaryPaths P scores W n o := by
  funext i
  simp only [firstBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,curveStack_left]
  exact congrArg (fun c : Σ p : ℕ, Coordinate p S P => c.2.empirical W n o) (curveStack_left scores m z mz i)

theorem curveStack_score_multiplier {O V : Type*} (scores : Fin d → OracleCoordinate d S P)
    (m : Fin l → CovariateCurve Z) (z : S → Z) (mz : Measurable z) (W : ℕ → O → S)
    {n : ℕ} (o : O) (w : Fin n → V → ℝ) (v : V) :
    firstBlock (a:=d) (b:=l) (multiplierPaths P (fun i => (curveStack scores m z mz i).2) W n o w v)
      = oracleStack scores W o w v := by
  funext i
  simp only [firstBlock,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply,
    multiplierPaths,jointPathSum,curveStack_left]
  exact congrArg (fun c : Σ p : ℕ, Coordinate p S P =>
    OracleBootstrap.pathSum (fun j : Fin n => c.2.response (W j.val o)) w v) (curveStack_left scores m z mz i)

/-- Each covariate slot is the centered empirical sum of the actual
functions at that threshold. -/
theorem curveStack_covariate_empirical {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    (scores : Fin d → OracleCoordinate d S P) (m : Fin l → CovariateCurve Z)
    (z : S → Z) (mz : Measurable z) (W : ℕ → O → S) (n : ℕ) (o : O) (j : Fin l) (t : Time) :
    (curveStack scores m z mz (Fin.natAdd d j)).2.empirical W n o t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, ((m j).value t.val (z (W i.val o)) - ∫ s, (m j).value t.val (z s) ∂P) := by
  have eq := congrArg (fun c : Σ p : ℕ, Coordinate p S P => c.2.empirical W n o t)
    (curveStack_right scores m z mz j)
  apply eq.trans
  simp only [Coordinate.empirical_apply,Coordinate.eval,CovariateCurve.oracle_eval]

/-- The entire covariate curve uses the same finite weight vector as the
likelihood fit. -/
theorem curveStack_covariate_multiplier {O V : Type*} (scores : Fin d → OracleCoordinate d S P)
    (m : Fin l → CovariateCurve Z) (z : S → Z) (mz : Measurable z) (W : ℕ → O → S)
    {n : ℕ} (o : O) (w : Fin n → V → ℝ) (v : V) (j : Fin l) (t : Time) :
    multiplierPaths P (fun i => (curveStack scores m z mz i).2) W n o w v (Fin.natAdd d j) t =
      FCLT.Chaining.projection (fun i : Fin n => (m j).value t.val (z (W i.val o))) w v := by
  have eq := congrArg (fun c : Σ p : ℕ, Coordinate p S P =>
    OracleBootstrap.pathSum (fun i : Fin n => c.2.response (W i.val o)) w v t) (curveStack_right scores m z mz j)
  apply eq.trans
  simp only [OracleBootstrap.pathSum_projection,Coordinate.response_apply,Coordinate.eval,CovariateCurve.oracle_eval]

end DRSelection.IntervalDR
