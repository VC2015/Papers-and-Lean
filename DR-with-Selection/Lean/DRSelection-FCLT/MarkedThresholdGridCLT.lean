import EmpiricalUnitMesh
import SquareIntegrableGridCLT
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace DRSelection.Empirical
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A single centered observation at an arbitrary finite list of threshold values. -/
noncomputable def markedRow (Y mark : S → ℝ) {k : ℕ} (times : Fin k → ℝ) (s : S) (j : Fin k) :=
  centeredCell μ (Y ⁻¹' Iic (times j)) mark s

omit [IsProbabilityMeasure μ] in
theorem measurable_markedRow (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {k : ℕ} (times : Fin k → ℝ) : Measurable (markedRow μ Y mark times) :=
  measurable_pi_lambda _ fun _ => (hm.indicator (hY measurableSet_Iic)).sub measurable_const

theorem markedRow_L2 (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) {k : ℕ} (times : Fin k → ℝ) (j : Fin k) :
    MemLp (fun a : Fin k → ℝ => a j) 2 (μ.map (markedRow μ Y mark times)) := by
  have rowmeas := measurable_markedRow μ Y mark hY hm times
  apply (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable rowmeas.aemeasurable).mpr
  apply MemLp.of_bound (((measurable_pi_apply j).comp rowmeas).aestronglyMeasurable) (2*M)
  exact ae_of_all _ (singleMoments μ (Y ⁻¹' Iic (times j)) (hY measurableSet_Iic) mark hm hM hb).1

noncomputable def markedGridGaussian (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) {k : ℕ} (times : Fin k → ℝ) :
    ProbabilityMeasure (Fin k → ℝ) :=
  DRSelection.CLT.populationGaussian (μ.map (markedRow μ Y mark times)) (markedRow_L2 μ Y mark hY hm hM hb times)

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem gridSum_eq (Y mark : S → ℝ) (Z : ℕ → Ω → S) {k : ℕ} (times : Fin k → ℝ) (n : ℕ) :
    DRSelection.CLT.scaledGridSum (fun i w => markedRow μ Y mark times (Z i w)) n =
    fun w j => threshold μ Y mark Z n w (times j) := by
  ext w j
  simp only [DRSelection.CLT.scaledGridSum,threshold,cellProcess,partialSum,markedRow,div_eq_mul_inv]
  rw [← Fin.sum_univ_eq_sum_range (fun i => centeredCell μ (Y ⁻¹' Iic (times j)) mark (Z i w))]
  ring

omit [IsProbabilityMeasure μ] in
theorem measurable_threshold_grid (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) {k : ℕ} (times : Fin k → ℝ) (n : ℕ) :
    Measurable (fun w j => threshold μ Y mark Z n w (times j)) := by
  rw [← gridSum_eq]
  exact DRSelection.CLT.measurable_scaledGridSum _ (fun i =>
    (measurable_markedRow μ Y mark hY hm times).comp (hZ i)) n

/-- For any finite vector of thresholds, the complete covariance, including
dependencies across thresholds and any singularities, follows from its common
one-observation law. -/
theorem marked_threshold_grid_clt (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M)
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i)=μ) {k : ℕ} (times : Fin k → ℝ) :
    Tendsto (fun n => ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω)
      (measurable_threshold_grid μ Y mark hY hm Z hZ times n).aemeasurable) atTop
      (𝓝 (markedGridGaussian μ Y mark hY hm hM hb times)) := by
  let row := markedRow μ Y mark times
  have hrm := measurable_markedRow μ Y mark hY hm times
  letI : IsProbabilityMeasure (μ.map row) := isProbabilityMeasure_map hrm.aemeasurable
  have law' (i : ℕ) : P.map (row ∘ Z i) = μ.map row := by
    rw [← Measure.map_map hrm (hZ i),law i]
  have hz (j : Fin k) : (∫ x, x j ∂μ.map row) = 0 := by
    rw [integral_map hrm.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    exact (singleMoments μ (Y ⁻¹' Iic (times j)) (hY measurableSet_Iic) mark hm hM hb).2.1
  have h := DRSelection.CLT.iid_grid_clt P (μ.map row) (fun i => row ∘ Z i)
    (fun i => hrm.comp (hZ i)) (indep.comp (fun _ => row) (fun _ => hrm)) law'
    (markedRow_L2 μ Y mark hY hm hM hb times) hz
  apply h.congr
  intro n
  apply ProbabilityMeasure.toMeasure_injective
  exact congrArg (fun f => P.map f) (gridSum_eq μ Y mark Z times n)

end DRSelection.Empirical
