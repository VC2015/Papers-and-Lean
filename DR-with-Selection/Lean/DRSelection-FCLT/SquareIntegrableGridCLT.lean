import IidGridCLT
import L2CharCLT

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace DRSelection.CLT

/-- For any fixed collection of centered square-integrable scores and covariate
moments, the normalized iid sum converges weakly to the centered Gaussian
with their full population covariance matrix. The covariance may be singular. -/
theorem iid_grid_clt {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin k → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ)
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ)
    (hzero : ∀ j, (∫ x, x j ∂μ) = 0) :
    Tendsto (scaledGridLaw P X hX) atTop (𝓝 (populationGaussian μ hlp)) := by
  apply iid_grid_limit_of_cf P μ X hX hi hlaw hlp hzero
  intro t
  have htm := (continuous_projection t).measurable
  letI : IsProbabilityMeasure (μ.map (projection t)) := isProbabilityMeasure_map htm.aemeasurable
  have hproj : MemLp (fun z : ℝ => z) 2 (μ.map (projection t)) := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id htm.aemeasurable).2
    exact memLp_finset_sum Finset.univ (fun j _ => (hlp j).const_mul (t j))
  have hm : (∫ z, id z ∂μ.map (projection t)) = 0 := by
    rw [integral_map htm.aemeasurable aestronglyMeasurable_id]
    exact projected_mean_zero μ t hlp hzero
  have hh := tendsto_charFun_pow_L2 (μ.map (projection t)) hproj hm
  rw [show (∫ z, z^2 ∂μ.map (projection t)) = ∫ x, (projection t x)^2 ∂μ from
    integral_map htm.aemeasurable (by fun_prop)] at hh
  exact hh

end DRSelection.CLT
