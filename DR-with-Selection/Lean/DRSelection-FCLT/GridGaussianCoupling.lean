import GridGaussianLaw
import CondBLTransfer

/-! Conditional bounded-Lipschitz comparison for a finite Gaussian vector.
Covariance factors multiply a shared vector of independent normal draws.
The truncated distance between the two resulting vectors bounds the supremum
over all bounded-Lipschitz tests. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Bootstrap
open scoped Topology
noncomputable section
namespace DRSelection.Inference
private abbrev normals (k : ℕ) := Measure.pi (fun _ : Fin k => gaussianReal 0 1)

/-- One common normal draw couples the two laws for rectangular factors of equal width. -/
noncomputable def gridCouplingBound {k s : ℕ} (A B : Fin k → Fin s → ℝ) : ℝ :=
  ∫ z, min 2 (dist (gridTransform A z) (gridTransform B z)) ∂normals s

theorem gridCouplingBound_self {k s : ℕ} (B : Fin k → Fin s → ℝ) : gridCouplingBound B B = 0 := by
  simp [gridCouplingBound]

theorem continuous_gridCouplingBound {k s : ℕ} (B : Fin k → Fin s → ℝ) :
    Continuous (fun A => gridCouplingBound A B) := by
  rw [continuous_iff_continuousAt]
  intro A
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
  · apply Eventually.of_forall
    intro C
    apply Continuous.aestronglyMeasurable
    unfold gridTransform
    fun_prop
  · exact .of_forall fun C => .of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) dist_nonneg)]
      exact min_le_left _ _
  · exact integrable_const _
  · filter_upwards with z
    apply Continuous.continuousAt
    unfold gridTransform
    fun_prop

theorem lawGap_le_gridCouplingBound {W : Type*} [MeasurableSpace W]
    (Q : Measure W) [IsProbabilityMeasure Q] {k s : ℕ}
    (X : W → (Fin k → ℝ)) (hX : AEMeasurable X Q) (A B : Fin k → Fin s → ℝ)
    (hN : Q.map X = gridGaussianLaw A) :
    lawGap Q X (gridGaussianLaw B) ≤ gridCouplingBound A B := by
  apply ciSup_le
  intro h
  have htest (C : Fin k → Fin s → ℝ) : (∫ z, h.test z ∂gridGaussianLaw C) =
      ∫ z, h.test (gridTransform C z) ∂normals s :=
    integral_map (gridTransform_measurable C).aemeasurable h.lip.continuous.aestronglyMeasurable
  have hq : (∫ w, h.test (X w) ∂Q) = ∫ z, h.test z ∂gridGaussianLaw A := by
    rw [← hN]
    exact (integral_map hX h.lip.continuous.aestronglyMeasurable).symm
  have hi (C : Fin k → Fin s → ℝ) : Integrable (fun z => h.test (gridTransform C z)) (normals s) :=
    (integrable_const (μ := normals s) (1:ℝ)).mono'
        (h.lip.continuous.measurable.comp (gridTransform_measurable C)).aestronglyMeasurable
        (.of_forall fun z => by simpa only [Real.norm_eq_abs] using h.bound _)
  have hm : Measurable (fun z => min 2 (dist (gridTransform A z) (gridTransform B z))) :=
    measurable_const.min ((gridTransform_measurable A).dist (gridTransform_measurable B))
  have hb : Integrable (fun z => min 2 (dist (gridTransform A z) (gridTransform B z))) (normals s) :=
    (integrable_const (μ := normals s) (2:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) dist_nonneg)]
      exact min_le_left _ _)
  rw [hq,htest A,htest B,← integral_sub (hi A) (hi B)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hb
  filter_upwards with z
  apply le_min
  · linarith [abs_sub (h.test (gridTransform A z)) (h.test (gridTransform B z)),
      h.bound (gridTransform A z),h.bound (gridTransform B z)]
  · simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.lip.dist_le_mul (gridTransform A z) (gridTransform B z)

end DRSelection.Inference
