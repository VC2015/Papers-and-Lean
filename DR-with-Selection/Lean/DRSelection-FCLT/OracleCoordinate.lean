import OracleEmpiricalPath
import ScoreCurveRate

/-! Each coordinate of a finite score vector can use its own smooth
coefficients and parameter curve. The selected strip probability controls
the observations at which the threshold indicator changes. -/
open MeasureTheory Set
open DRSelection.GaussianDyadic DRSelection.FCLT.Brackets DRSelection.FCLT.Chaining
open scoped NNReal
noncomputable section
namespace DRSelection.JointScore

structure OracleCoordinate (p : ℕ) (S : Type*) [MeasurableSpace S] (P : Measure S) where
  θ : Interval → Fin p → ℝ
  box : ∀ t i, θ t i ∈ Icc 0 1
  T : ℝ≥0
  curve : LipschitzWith T θ
  a : (Fin p → ℝ) → S → ℝ
  b : (Fin p → ℝ) → S → ℝ
  D : Set S
  Y : S → ℝ
  hD : MeasurableSet D
  hY : Measurable Y
  meas : ∀ x, Measurable (a x) ∧ Measurable (b x)
  L : ℝ
  B : ℝ
  M : ℝ
  hL : 0 ≤ L
  hB : 0 ≤ B
  hM : 0 ≤ M
  lip : ScoreLipschitz a b L
  jump : ∀ x : Fin p → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ s ∈ D, |b x s| ≤ B
  stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l)
  K : ℝ
  bound : ∀ t w, |marked (a (θ t)) (b (θ t)) D Y t.val w| ≤ K

namespace OracleCoordinate
variable {p : ℕ} {S : Type*} [MeasurableSpace S] {P : Measure S}

noncomputable def eval (G : OracleCoordinate p S P) (t : Interval) := marked (G.a (G.θ t)) (G.b (G.θ t)) G.D G.Y t.val

theorem measurable (G : OracleCoordinate p S P) (t : Interval) : Measurable (G.eval t) :=
  (G.meas _).1.add ((G.meas _).2.ite (G.hD.inter (measurableSet_le G.hY measurable_const)) measurable_const)

theorem lp [IsProbabilityMeasure P] (G : OracleCoordinate p S P) (t : Interval) : MemLp (G.eval t) 2 P :=
  MemLp.of_bound (G.measurable t).aestronglyMeasurable G.K (ae_of_all _ (G.bound t))

theorem increment [IsProbabilityMeasure P] (G : OracleCoordinate p S P) (s t : Interval) :
    (∫ w, (G.eval s w-G.eval t w)^2 ∂P) ≤ (8*(G.L*G.T)^2+2*G.B^2*G.M)*|s.val-t.val| :=
  ScoreLimit.score_curve_increment P G.θ G.box G.curve G.a G.b (fun _ => (G.meas _).1)
    (fun _ => (G.meas _).2) G.D G.Y G.hD G.hY G.L G.B G.M G.hL G.hB G.lip G.jump G.stripBound s t

end OracleCoordinate
end DRSelection.JointScore
