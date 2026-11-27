import CovariateBootstrap
open MeasureTheory ProbabilityTheory Filter
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ScoreCovariates

/-- The score process and any finite collection of square-integrable
covariate moments share one continuous Gaussian limit. Multipliers resample
the original joint rows, so both experiments have the same cross-covariances. -/
theorem common_fclt {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {d : ℕ} {p : Fin d → ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (g : (i : Fin d) → Coordinate (p i) S P) {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ ν : ProbabilityMeasure (Fin d → C(Interval,ℝ)), IsTightMeasureSet {(ν : Measure (Fin d → C(Interval,ℝ)))} ∧
      Marginals P g ν ∧
      (∀ test : (Fin d → Path) →ᵇ ℝ, let νpath := (ν : Measure (Fin d → C(Interval,ℝ))).map (vectorEmbed d)
        Tendsto (fun n => OuterWeak.upper μ (fun o => test (fun c => (g c).empirical W n o))) atTop (𝓝 (∫ z, test z ∂νpath)) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => test (fun c => (g c).empirical W n o))) atTop (𝓝 (∫ z, test z ∂νpath))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o =>
        lawGap (Q n) (multiplierPaths P g W n o (w n)) ((ν : Measure _).map (vectorEmbed d))) := by
  obtain ⟨ν,tight,marg⟩ := common_target P g
  exact ⟨ν,tight,marg,ordinary_to μ P W mw iid law g ν marg,conditional_to μ P W mw iid law g Q w hw hi hN ν marg⟩

end DRSelection.ScoreCovariates
