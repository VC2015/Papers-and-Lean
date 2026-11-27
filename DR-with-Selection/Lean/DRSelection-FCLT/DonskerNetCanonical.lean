import DonskerNetTangent
import DonskerNetMoments

/-! The ordinary Donsker hypothesis gives a tight limit in the paper's
actual tangent space of L²(P)-uniformly continuous covariate paths. -/
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta

/-- Tightness and mean-square continuity of the empirical increments imply
tightness on compact subsets of the manuscript's covariate tangent space. -/
theorem canonical_covariates_tightIn {S I : Type*} [MeasurableSpace S] [TopologicalSpace I] [DiscreteTopology I]
    [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    (P : Measure S) [IsProbabilityMeasure P] (m : S → I →ᵇ ℝ)
    (meas : ∀ i, Measurable (fun z => m z i)) (lp : ∀ i, MemLp (fun z => m z i) 2 P)
    (X : (n : ℕ) → (Fin n → S) → I →ᵇ ℝ)
    (row : ∀ n x i, X n x i = (Real.sqrt n)⁻¹ * ∑ j : Fin n, (m (x j) i - ∫ z, m z i ∂P))
    (ν : ProbabilityMeasure (I →ᵇ ℝ)) (tight : IsTightMeasureSet {(ν : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (X n x))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) :
    TightIn ν (uniformIndexPaths (fun i j => Real.sqrt (∫ s, (m s i-m s j)^2 ∂P))) := by
  have hm := TwoClass.canonical_hj_increment_moments P m meas lp X row ν hj
  apply tightIn_uniform_index ν tight _ (fun _ _ => Real.sqrt_nonneg _) (fun i j => (hm i j).1)
  intro i j
  rw [Real.sq_sqrt (integral_nonneg (fun s => sq_nonneg (m s i-m s j)))]
  exact (hm i j).2

end DRSelection.HadamardDelta
