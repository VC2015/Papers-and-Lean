import SmoothScoreTarget
import OracleCurveHJ
import OracleScoreCurve
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.Inference DRSelection.Inference.GridConsistency DRSelection.Bootstrap
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.OracleBootstrap
open DRSelection.Empirical DRSelection.FCLT.Brackets DRSelection.FCLT.Chaining
open scoped Topology BoundedContinuousFunction NNReal
noncomputable section
namespace DRSelection.ScoreLimit
private noncomputable def commonScoreCurveLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] commonScoreCurveLocalInstance0
private noncomputable def commonScoreCurveLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] commonScoreCurveLocalInstance1

/-- The ordinary and conditionally centered Gaussian multiplier processes of
one oracle score, with both coefficients varying along the same Lipschitz
parameter curve, converge to a common continuous Gaussian process. -/
theorem common_oracle_score_fclts {O S : Type*} [MeasurableSpace O] [MeasurableSpace S] {d : ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P)
    (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) {T : ℝ≥0} (hθ : LipschitzWith T θ)
    (a b : (Fin d → ℝ) → S → ℝ) (ma : ∀ x, Measurable (a x)) (mb : ∀ x, Measurable (b x))
    (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (K : ℝ) (bound : ∀ (t : Interval) s, |marked (a (θ t)) (b (θ t)) D Y t.val s| ≤ K)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    let G := fun t : Interval => marked (a (θ t)) (b (θ t)) D Y t.val
    let hG := raw_score_measurable θ a b ma mb D Y hD hY
    let h2 := fun t => (MemLp.of_bound ((hG t).aestronglyMeasurable) K (ae_of_all P (bound t)) : MemLp (G t) 2 P)
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      (∀ (k : ℕ) (t : Fin k → Interval),
        (ν : Measure C(Interval,ℝ)).map (fun u j => u (t j)) = (centeredGridLaw P G hG h2 t : Measure _)) ∧
      (∀ test : Path →ᵇ ℝ,
        Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun x => test (oracleEmpiricalPath P G K bound W n x)))
          atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) ∧
        Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun x => test (oracleEmpiricalPath P G K bound W n x)))
          atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n x => lawGap (Q n)
        (pathSum (fun i : Fin n => oracleRow θ a b D Y K bound (W i.val x)) (w n))
        ((ν : Measure C(Interval,ℝ)).map embed)) := by
  intro G hG h2
  obtain ⟨ν,htight,hg⟩ := smooth_score_target P θ box hθ a b ma mb D Y hD hY L B M hL hB coeff jump stripBound K bound
  refine ⟨ν,htight,hg,?_,?_⟩
  · intro test
    apply oracle_curve_hj μ P W mw hiid law θ box hθ.continuous a b D Y hD hY (fun x => ⟨ma x,mb x⟩) L B M hL hB hM coeff jump stripBound K bound ν _ test
    exact fun m => hg _ (fun j => (node m j).val)
  · have hp : Pairwise (fun i j => IndepFun (W i) (W j) μ) := fun _ _ h => hiid.indepFun h
    have hs (i : ℕ) : IdentDistrib (W i) (W 0) μ μ :=
      ⟨(mw i).aemeasurable,(mw 0).aemeasurable,(law i).trans (law 0).symm⟩
    have hbase : IdentDistrib (W 0) id μ P := ⟨(mw 0).aemeasurable,aemeasurable_id,by simp [law]⟩
    apply oracle_score_curve_fclt μ P W mw hp hs hbase θ box hθ.continuous a b ma mb D Y hD hY
      L B M hL hB hM coeff jump stripBound K bound Q w hw hi hN (ν : Measure C(Interval,ℝ))
    intro m
    let t := fun j => (node m j).val
    have hv : Matrix.PosSemidef (popCov P (fun j => G (t j))) := by
      rw [← gridMoment_centeredRow P G hG h2 t]
      exact DRSelection.CLT.gridMoment_psd _ (centeredRow_L2 P G hG h2 t)
    exact ⟨hv,(hg _ t).trans (centeredGridLaw_eq P G hG h2 t hv)⟩

end DRSelection.ScoreLimit
