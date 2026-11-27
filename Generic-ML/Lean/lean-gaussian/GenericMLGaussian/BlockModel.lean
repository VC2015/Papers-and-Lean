import GenericMLGaussian.BlockMatrices
import GenericMLGaussian.BlockFit
import GenericMLGaussian.GaussianOLSSandwich

/-! The data of a regular conditional row in Appendix J. The two blocks of
random variables below are the block Gram matrices and the scores at the
population coefficient. The field `fit` gives the finite-sample normal
equation on nonsingular samples. -/
open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.BlockPaper
open MatrixStudentization BlockSandwich
noncomputable section
universe u

structure Row (d : ℕ) (c C : ℝ) where
  Ω : Type u
  [mΩ : MeasurableSpace Ω]
  g : ℕ
  pos : 0 < g
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  K : Fin g → Ω → Mat d
  U : Fin g → Ω → BlockScore.E d
  delta : Ω → BlockScore.E d
  mK : ∀ i, Measurable (K i)
  mU : ∀ i, Measurable (U i)
  indepK : Pairwise (fun i j => IndepFun (K i) (K j) P)
  indepU : iIndepFun U P
  gramPSD : ∀ i ω, (K i ω).PosSemidef
  iK : ∀ i, Integrable (fun ω => opSize (K i ω) ^ (3/2:ℝ)) P
  uLp : ∀ i, MemLp (U i) 3 P
  gramMom : (∑ i, ∫ ω, opSize (K i ω) ^ (3/2:ℝ) ∂P) / (g:ℝ) ≤ C
  scoreMom : (∑ i, ∫ ω, ‖U i ω‖ ^ 3 ∂P) / (g:ℝ) ≤ C
  zero : ∑ i, BlockScore.meanScore P U i = 0
  gramLower : GaussianOLSMoments.lowerForm (popGram P K) c
  covLower : GaussianOLSMoments.lowerForm (BlockScore.blockCov P U) c
  fit : ∀ ω, (empGram K ω).det ≠ 0 → Real.sqrt g • delta ω =
    toEuclideanCLM (𝕜 := ℝ) (empGram K ω)⁻¹ (BlockScore.normalizedSum U ω)

attribute [instance] Row.mΩ Row.prob

namespace Row
variable {d : ℕ} {c C : ℝ}
def popPair (r : Row d c C) : Mat d × Mat d :=
  (popGram r.P r.K, BlockScore.blockCov r.P r.U)

def samplePair (r : Row d c C) (ω : r.Ω) : Mat d × Mat d :=
  (empGram r.K ω, fittedMeat r.K r.U r.delta ω)

def statistic (r : Row d c C) (feasible : Bool) (ω : r.Ω) :=
  BlockFit.statistic feasible r.popPair (r.samplePair ω) r.g (r.delta ω)

def driftSize (r : Row d c C) : ℝ := opSize (BlockScore.drift r.P r.U)

def covError (r : Row d c C) (relative : Bool) (ω : r.Ω) : ℝ :=
  if relative then dist (1 : Mat d) (sandwich (r.samplePair ω) * (sandwich r.popPair)⁻¹)
  else opSize (sandwich (r.samplePair ω) - sandwich r.popPair)

end Row

/-- In fixed dimension the Euclidean operator norm is bounded by a
dimension-dependent multiple of the maximum absolute entry. -/
theorem opSizeEntryBound (d : ℕ) : ∃ k > (0:ℝ), ∀ A : Mat d, opSize A ≤ k * ‖A‖ := by
  let f := (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).toAlgEquiv.toLinearMap
  let F : (Fin d → Fin d → ℝ) →L[ℝ] (BlockScore.E d →L[ℝ] BlockScore.E d) := f.toContinuousLinearMap
  refine ⟨‖F‖+1,by positivity,fun A => ?_⟩
  exact (F.le_opNorm A).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end
end GenericML.BlockPaper
