import GenericMLGaussian.ObservedBlockData
import GenericMLGaussian.BlockModel

/-! A regular conditional law of arbitrary observed blocks supplies every
field of the heterogeneous least-squares theorem. The block moment conditions
and the population normal equation are stated at the coefficient of interest. -/
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.ObservedBlocks
open MatrixStudentization BlockSandwich
noncomputable section
universe u
variable {d g : ℕ} {Ω : Type u} [MeasurableSpace Ω]

def grams (W : Fin g → Ω → Data d) (i : Fin g) (w : Ω) := gram (W i w)
def crosses (W : Fin g → Ω → Data d) (i : Fin g) (w : Ω) := cross (W i w)
def scores (W : Fin g → Ω → Data d) (b : BlockScore.E d) (i : Fin g) (w : Ω) := score b (W i w)
def coefficient (W : Fin g → Ω → Data d) (w : Ω) := BlockFit.blockCoefficient (grams W) (crosses W) w

omit [MeasurableSpace Ω] in
theorem pooledNormalEquation (W : Fin g → Ω → Data d) (b : BlockScore.E d) (w : Ω)
    (hq : (empGram (grams W) w).det ≠ 0) :
    Real.sqrt g • (coefficient W w-b) =
      toEuclideanCLM (𝕜:=ℝ) (empGram (grams W) w)⁻¹ (BlockScore.normalizedSum (scores W b) w) := by
  have obs : scores W b = fun i z => crosses W i z - toEuclideanCLM (𝕜:=ℝ) (grams W i z) b := by
    funext i z
    exact score_eq _ _
  rw [obs]
  exact BlockFit.pooledFitIdentity (grams W) (crosses W) b w hq

omit [MeasurableSpace Ω] in
/-- Every entry in the fitted sandwich is formed from the ordinary residual
evaluated at the pooled coefficient, including on singular samples. -/
theorem fittedMeatEntry (W : Fin g → Ω → Data d) (b : BlockScore.E d)
    (w : Ω) (j k : Fin d) :
    fittedMeat (grams W) (scores W b) (fun z => coefficient W z-b) w j k =
      (∑ i, score (coefficient W w) (W i w) j * score (coefficient W w) (W i w) k)/(g:ℝ) := by
  have residual (i : Fin g) :
      scores W b i w - toEuclideanCLM (𝕜:=ℝ) (grams W i w) (coefficient W w-b) =
      score (coefficient W w) (W i w) := by
    simp only [scores,score_eq,grams,map_sub]
    abel
  change (∑ i, outer (scores W b i w - toEuclideanCLM (𝕜:=ℝ) (grams W i w) (coefficient W w-b)) j k)/(g:ℝ) = _
  simp only [residual,outer]

/-- Construction from the primitive independent blocks. Both the fitted
coefficient and the fitted-score replacement are computed from the rows. -/
def toRow {c C : ℝ} (hg : 0<g) (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Fin g → Ω → Data d) (mw : ∀ i, Measurable (W i)) (ind : iIndepFun W P)
    (b : BlockScore.E d)
    (iK : ∀ i, Integrable (fun w => opSize (grams W i w)^(3/2:ℝ)) P)
    (uLp : ∀ i, MemLp (scores W b i) 3 P)
    (gramMom : (∑ i, ∫ w, opSize (grams W i w) ^ (3/2:ℝ) ∂P) / (g:ℝ) ≤ C)
    (scoreMom : (∑ i, ∫ w, ‖scores W b i w‖^3 ∂P) / (g:ℝ) ≤ C)
    (zero : ∑ i, BlockScore.meanScore P (scores W b) i = 0)
    (loQ : GaussianOLSMoments.lowerForm (popGram P (grams W)) c)
    (loCov : GaussianOLSMoments.lowerForm (BlockScore.blockCov P (scores W b)) c) :
    BlockPaper.Row d c C where
  Ω := Ω
  g := g
  pos := hg
  P := P
  K := grams W
  U := scores W b
  delta := fun w => coefficient W w-b
  mK := fun i => measurable_gram.comp (mw i)
  mU := fun i => (measurable_score b).comp (mw i)
  indepK := fun _ _ hij => (ind.indepFun hij).comp measurable_gram measurable_gram
  indepU := ind.comp (fun _ => score b) (fun _ => measurable_score b)
  gramPSD := fun i w => gramPSD (W i w)
  iK := iK
  uLp := uLp
  gramMom := gramMom
  scoreMom := scoreMom
  zero := zero
  gramLower := loQ
  covLower := loCov
  fit := pooledNormalEquation W b

end
end GenericML.ObservedBlocks
