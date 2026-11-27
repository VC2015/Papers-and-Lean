import GenericMLGaussian.HeterogeneousScores
import GenericMLGaussian.ScoreCovariance
import GenericMLGaussian.GramBounds

/-! The covariance and normalized sum on one conditional law of a row. -/
open MeasureTheory ProbabilityTheory Finset Matrix
namespace GenericML.BlockScore
open GaussianOLS MatrixStudentization
noncomputable section
variable {d g : ℕ} {Ω : Type*} [MeasurableSpace Ω]
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def meanScore (P : Measure Ω) (U : Fin g → Ω → E d) (i : Fin g) := ∫ w, U i w ∂P

def centered (P : Measure Ω) (U : Fin g → Ω → E d) (i : Fin g) (w : Ω) :=
  U i w - meanScore P U i

def normalizedSum (U : Fin g → Ω → E d) (w : Ω) :=
  (Real.sqrt (g : ℝ))⁻¹ • ∑ i, U i w

def blockCov (P : Measure Ω) (U : Fin g → Ω → E d) : Mat d := fun j k =>
  (∑ i, ∫ w, centered P U i w j * centered P U i w k ∂P) / (g : ℝ)

def drift (P : Measure Ω) (U : Fin g → Ω → E d) : Mat d := fun j k =>
  (∑ i, meanScore P U i j * meanScore P U i k) / (g : ℝ)

def white (Q J : Mat d) := toEuclideanCLM (𝕜 := ℝ) (multiplier (Q,J))

theorem normalizedSum_centered (P : Measure Ω) (U : Fin g → Ω → E d)
    (h : ∑ i, meanScore P U i = 0) : normalizedSum (centered P U) = normalizedSum U := by
  funext w
  simp [normalizedSum, centered, Finset.sum_sub_distrib, h]

theorem centered_memLp (P : Measure Ω) [IsProbabilityMeasure P] (U : Fin g → Ω → E d)
    {p : ENNReal} (h : ∀ i, MemLp (U i) p P) (i : Fin g) : MemLp (centered P U i) p P :=
  (h i).sub (memLp_const _)

theorem centered_zero (P : Measure Ω) [IsProbabilityMeasure P] (U : Fin g → Ω → E d)
    (hi : ∀ i, Integrable (U i) P) (i : Fin g) : (∫ w, centered P U i w ∂P) = 0 := by
  unfold centered meanScore
  rw [integral_sub (hi i) (integrable_const _)]
  simp

theorem centered_independent (P : Measure Ω) (U : Fin g → Ω → E d) (h : iIndepFun U P) :
    iIndepFun (centered P U) P :=
  h.comp (fun i x => x - meanScore P U i) (fun _ => measurable_id.sub measurable_const)

end
end GenericML.BlockScore
