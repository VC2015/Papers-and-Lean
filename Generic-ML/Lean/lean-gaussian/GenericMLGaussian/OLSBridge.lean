import GenericMLGaussian.OLSFit
import GenericMLGaussian.GaussianOLSSandwich
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-! The statistic in Lemma D.1 uses the fitted regression, including the
sample normal equation. Singular sample Grams can be assigned any estimate
because their probability vanishes uniformly on the population class. -/
open MeasureTheory ProbabilityTheory Matrix Finset Set Filter
open scoped Topology Matrix.Norms.L2Operator
open scoped Matrix.Norms.Elementwise
namespace GenericML.GaussianOLS
open GaussianOLSMoments MatrixStudentization
noncomputable section
variable {d n : ℕ} {Ω : Type*}

theorem singularGram_concentrate (d : ℕ) {δ C c p : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : Fin n → Ω → Obs d) (_ : ∀ i, IdentDistrib (W i) id μ P)
      (_ : Pairwise (fun i j => IndepFun (W i) (W j) μ))
      (_ : Integrable (weight δ) P) (_ : (∫ w,weight δ w ∂P) ≤ C)
      (_ : lowerForm (gram (population P)) c),
      μ.real {ω | (gram (empirical n W ω)).det = 0} ≤ p := by
  let K := conditioned d (1+C) c
  let U := {A : Mat d | A.det ≠ 0}
  have hopen : IsOpen U := isOpen_ne.preimage continuous_id.matrix_det
  obtain ⟨r,hr,near⟩ := (compact_conditioned (d:=d) (1+C) c).exists_thickening_subset_open hopen
    (show K ⊆ U from fun _ h => (posDef_of_conditioned hc h).det_pos.ne')
  obtain ⟨N,hN⟩ := estimatedPair_concentrate d (C:=C) hδ hc hr hp
  refine ⟨N,?_⟩
  intro n hn P _ Ω _ μ _ W iid ind iw hw low
  have mem := populationGram_class P hδ iw hw low
  apply (measureReal_mono (μ:=μ) _).trans (hN n hn P μ W iid ind iw hw mem)
  intro ω zero
  by_contra h
  change ¬ r ≤ dist (estimatedPair (population P)) (estimatedPair (empirical n W ω)) at h
  have small := lt_of_not_ge h
  have gr : dist (gram (empirical n W ω)) (gram (population P)) < r :=
    (dist_comm _ _).trans_lt ((le_max_left _ _).trans_lt small)
  have loc : gram (empirical n W ω) ∈ Metric.thickening r K := by
    exact Metric.mem_thickening_iff.2 ⟨_,mem,gr⟩
  exact (near loc) zero

end
end GenericML.GaussianOLS
