import ScoreCurveRate
import CenteredCurveTarget
open MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.FCLT.Brackets DRSelection.FCLT.Chaining
open scoped NNReal
noncomputable section
namespace DRSelection.ScoreLimit
variable {d : ℕ} {S : Type*} [MeasurableSpace S]
private noncomputable def smoothScoreTargetLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] smoothScoreTargetLocalInstance0

theorem raw_score_measurable (θ : Interval → Fin d → ℝ)
    (a b : (Fin d → ℝ) → S → ℝ) (ma : ∀ x, Measurable (a x)) (mb : ∀ x, Measurable (b x))
    (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y) (t : Interval) :
    Measurable (marked (a (θ t)) (b (θ t)) D Y t.val) :=
  (ma _).add (Measurable.ite (hD.inter (measurableSet_le hY measurable_const)) (mb _) measurable_const)

/-- The Gaussian target of the changing score has the finite laws of the
ordinary centered observations at all thresholds. -/
theorem smooth_score_target (P : Measure S) [IsProbabilityMeasure P]
    (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) {T : ℝ≥0} (hθ : LipschitzWith T θ)
    (a b : (Fin d → ℝ) → S → ℝ) (ma : ∀ x, Measurable (a x)) (mb : ∀ x, Measurable (b x))
    (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (K : ℝ) (bound : ∀ (t : Interval) s, |marked (a (θ t)) (b (θ t)) D Y t.val s| ≤ K) :
    let G := fun (t : Interval) => marked (a (θ t)) (b (θ t)) D Y t.val
    let hG := raw_score_measurable θ a b ma mb D Y hD hY
    let h2 := fun t => (MemLp.of_bound ((hG t).aestronglyMeasurable) K (ae_of_all P (bound t)) : MemLp (G t) 2 P)
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      ∀ (k : ℕ) (t : Fin k → Interval),
        (ν : Measure C(Interval,ℝ)).map (fun u j => u (t j)) = (centeredGridLaw P G hG h2 t : Measure _) := by
  intro G hG h2
  apply centered_curve_target P G hG h2 (8*(L*T)^2+2*B^2*M)
  exact score_curve_increment P θ box hθ a b ma mb D Y hD hY L B M hL hB coeff jump stripBound

end DRSelection.ScoreLimit
