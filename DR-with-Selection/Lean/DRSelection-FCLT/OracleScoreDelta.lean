import SmoothScoreTarget
import OracleCurveHJ
import ContinuousPathDelta

open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.Empirical
open DRSelection.FCLT.Brackets DRSelection.FCLT.Chaining DRSelection.HadamardDelta
open scoped Topology BoundedContinuousFunction NNReal
noncomputable section
namespace DRSelection.ScoreLimit

/-- Along a Lipschitz parameter curve, the centered score determines its own
continuous Gaussian limit. A tangentially differentiable functional of the
score has the image of that limit under its derivative, with convergence
tested by upper and lower expectations. -/
theorem oracle_score_hj_delta {O S F : Type*} [MeasurableSpace O] [MeasurableSpace S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {d : ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i) = P)
    (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) {T : ℝ≥0} (hθ : LipschitzWith T θ)
    (a b : (Fin d → ℝ) → S → ℝ) (ma : ∀ x, Measurable (a x)) (mb : ∀ x, Measurable (b x))
    (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) (coeff : ScoreLipschitz a b L)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (K : ℝ) (bound : ∀ (t : Interval) w, |marked (a (θ t)) (b (θ t)) D Y t.val w| ≤ K)
    {φ : IntervalPaths.Path → F} {A : Set IntervalPaths.Path} {x : IntervalPaths.Path}
    {J : IntervalPaths.Path →L[ℝ] F} {s : ℕ → ℝ}
    (deriv : HasTangentialDeriv φ A (Set.range embed) x J)
    (hs : Tendsto s atTop (𝓝 0)) (positive : ∀ᶠ n in atTop, 0 < s n) :
    let G := fun t : Interval => marked (a (θ t)) (b (θ t)) D Y t.val
    let mG := raw_score_measurable θ a b ma mb D Y hD hY
    let sqG := fun t => (MemLp.of_bound (mG t).aestronglyMeasurable K (ae_of_all P (bound t)) : MemLp (G t) 2 P)
    let V := oracleEmpiricalPath P G K bound W
    Tendsto (fun n => μ {w | x+s n • V n w ∉ A}) atTop (𝓝 0) →
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      (∀ (k : ℕ) (t : Fin k → Interval), (ν : Measure C(Interval,ℝ)).map (fun u j => u (t j)) =
        (centeredGridLaw P G mG sqG t : Measure _)) ∧
      ∀ g : F →ᵇ ℝ,
        let target := ((ν : Measure C(Interval,ℝ)).map embed).map J
        Tendsto (fun n => OuterWeak.upper μ (fun w => g (change φ x (s n) (V n w)))) atTop
          (𝓝 (∫ y, g y ∂target)) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun w => g (change φ x (s n) (V n w)))) atTop
          (𝓝 (∫ y, g y ∂target)) := by
  intro G mG sqG V domain
  obtain ⟨ν,tight,finite⟩ := smooth_score_target P θ box hθ a b ma mb D Y hD hY L B M
    hL hB coeff jump stripBound K bound
  refine ⟨ν,tight,finite,?_⟩
  intro g
  apply continuous_path_hj_delta (fun _ => ⟨μ,inferInstance⟩) V ν tight deriv hs positive _ domain g
  intro test
  exact (oracle_curve_hj μ P W mW iid law θ box hθ.continuous a b D Y hD hY (fun x => ⟨ma x,mb x⟩)
    L B M hL hB hM coeff jump stripBound K bound ν (fun m => finite _ (fun j => (node m j).val)) test).1

end DRSelection.ScoreLimit
