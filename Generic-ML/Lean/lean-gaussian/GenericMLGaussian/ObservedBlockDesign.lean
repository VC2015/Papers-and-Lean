import GenericMLGaussian.ObservedBlocks
import GenericMLGaussian.PaperJDesign

/-! Instantiating Lemma J.1 directly from the observed weighted responses and
regressors at each design value. The design-level distributions are the actual
conditional laws from the joint experiment. -/
open Finset Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.ObservedBlocks
open MatrixStudentization BlockPaper BlockSandwich
noncomputable section
universe u v w
variable {ι : Type u} {l : Filter ι} {d : ℕ} {c C : ℝ} {s : Design.{u,v,w} ι l}

/-- Primitive assumptions on each regular realization of the design. The
score `scores W b` is computed from the reported weighted data at `b`. -/
structure Regular {Ω : Type*} [MeasurableSpace Ω] {g : ℕ} (P : Measure Ω)
    (W : Fin g → Ω → Data d) (b : BlockScore.E d) (c C : ℝ) : Prop where
  pos : 0 < g
  dataMeas : ∀ i, Measurable (W i)
  independent : iIndepFun W P
  integrableGram : ∀ i, Integrable (fun w => opSize (grams W i w)^(3/2:ℝ)) P
  integrableScore : ∀ i, MemLp (scores W b i) 3 P
  gramMoment : (∑ i, ∫ w, opSize (grams W i w)^(3/2:ℝ) ∂P)/(g:ℝ) ≤ C
  scoreMoment : (∑ i, ∫ w, ‖scores W b i w‖^3 ∂P)/(g:ℝ) ≤ C
  normalEquation : ∑ i, BlockScore.meanScore P (scores W b) i = 0
  gramLower : GaussianOLSMoments.lowerForm (popGram P (grams W)) c
  covLower : GaussianOLSMoments.lowerForm (BlockScore.blockCov P (scores W b)) c

structure Study (s : Design.{u,v,w} ι l) (d : ℕ) (c C : ℝ) where
  data : ∀ i (h : s.H i), Fin (s.g i h) → s.X i → Data d
  beta : ∀ i, s.H i → BlockScore.E d
  assumptions : ∀ i h, h ∈ s.reg i → Regular (s.κ i h) (data i h) (beta i h) c C

namespace Study
variable (S : Study s d c C)

def row (i : ι) (h : s.H i) (good : h ∈ s.reg i) : Row d c C :=
  let x := S.assumptions i h good
  toRow x.pos (s.κ i h) (S.data i h) x.dataMeas x.independent (S.beta i h)
    x.integrableGram x.integrableScore x.gramMoment x.scoreMoment x.normalEquation x.gramLower x.covLower

def drift (i : ι) (h : s.H i) :=
  opSize (BlockScore.drift (s.κ i h) (scores (S.data i h) (S.beta i h)))

def popPair (i : ι) (h : s.H i) :=
  (popGram (s.κ i h) (grams (S.data i h)), BlockScore.blockCov (s.κ i h) (scores (S.data i h) (S.beta i h)))

/-- The sample meat uses the scores at the observed pooled coefficient. -/
def samplePair (i : ι) (h : s.H i) (w : s.X i) : Mat d × Mat d :=
  let W := S.data i h
  (empGram (grams W) w, rawMeat (fun j z => score (coefficient W z) (W j z)) w)

theorem samplePair_eq_row (i : ι) (h : s.H i) (good : h ∈ s.reg i) (w : s.X i) :
    S.samplePair i h w = (S.row i h good).samplePair w := by
  apply Prod.ext
  · rfl
  ext j k
  exact (fittedMeatEntry (S.data i h) (S.beta i h) w j k).symm

def statistic (b : Bool) (i : ι) (x : s.H i × s.X i) :=
  BlockFit.statistic b (S.popPair i x.1) (S.samplePair i x.1 x.2) (s.g i x.1)
    (coefficient (S.data i x.1) x.2-S.beta i x.1)

def covError (relative : Bool) (i : ι) (x : s.H i × s.X i) :=
  let V := sandwich (S.popPair i x.1)
  let est := sandwich (S.samplePair i x.1 x.2)
  if relative then dist (1 : Mat d) (est*V⁻¹) else opSize (est-V)

/-- The law representation in the Gaussian conclusion follows from the raw
observations on the evaluation space itself. -/
theorem representsStatistic (b : Bool) :
    s.Represents b S.drift (S.statistic b) (fun r : Row.{w} d c C => r.statistic b) := by
  intro i h good
  refine ⟨S.row i h good,rfl, fun _ => le_rfl,?_⟩
  intro A _
  have point (w : s.X i) : S.statistic b i (h,w) = (S.row i h good).statistic b w := by
    unfold statistic Row.statistic
    rw [S.samplePair_eq_row i h good]
    rfl
  simp only [point]
  rfl

/-- The conditional-law representation for the observed sandwich uses the
same regular row as the Gaussian statistic. -/
theorem representsCovError (relative : Bool) :
    s.Represents true S.drift (S.covError relative) (fun r : Row.{w} d c C => r.covError relative) := by
  intro i h good
  refine ⟨S.row i h good,rfl, fun _ => le_rfl,?_⟩
  intro A _
  have point (w : s.X i) : S.covError relative i (h,w) = (S.row i h good).covError relative w := by
    unfold covError Row.covError
    rw [S.samplePair_eq_row i h good]
    rfl
  simp only [point]
  rfl

end Study
end
end GenericML.ObservedBlocks
