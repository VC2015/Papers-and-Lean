import GenericMLGaussian.ScoreCovariance

/-! A zero-dimensional Euclidean observation has only one possible value.
Its law agrees exactly with the standard Gaussian on every set. -/
open Set MeasureTheory ProbabilityTheory
namespace GenericML.BlockPaper
noncomputable section

theorem zeroDimensionLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Ω → EuclideanSpace ℝ (Fin 0)) (G : Ω' → EuclideanSpace ℝ (Fin 0))
    (A : Set (EuclideanSpace ℝ (Fin 0))) :
    μ.real (F ⁻¹' A) = ν.real (G ⁻¹' A) := by
  have only (v : EuclideanSpace ℝ (Fin 0)) : v = 0 := by ext i; exact Fin.elim0 i
  by_cases h : (0 : EuclideanSpace ℝ (Fin 0)) ∈ A
  · have all : A = univ := eq_univ_of_forall fun v => (only v) ▸ h
    simp [all]
  · have none : A = ∅ := eq_empty_iff_forall_notMem.mpr fun v => (only v) ▸ h
    simp [none]

theorem zeroDimensionGaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → EuclideanSpace ℝ (Fin 0)) (A : Set (EuclideanSpace ℝ (Fin 0))) :
    μ.real (F ⁻¹' A) = (stdGaussian _).real A :=
  zeroDimensionLaw μ (stdGaussian _) F id A

end
end GenericML.BlockPaper
