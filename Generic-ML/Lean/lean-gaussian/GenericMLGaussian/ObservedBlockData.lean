import GenericMLGaussian.BlockMatrices
import GenericMLGaussian.VillageDesign

/-! The observable blocks of Lemma J.1. A block contains a finite array of
weighted response–regressor pairs. Its number of rows may itself be random. -/
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.ObservedBlocks
open MatrixStudentization
noncomputable section
variable {d : ℕ}
abbrev Data (d : ℕ) := Σ m : ℕ, Fin m → ℝ × BlockScore.E d

def gram (D : Data d) : Mat d := Village.gram (fun t => (D.2 t).2)
def cross (D : Data d) : BlockScore.E d := Village.score (fun t => (D.2 t).2) (fun t => (D.2 t).1)
def score (b : BlockScore.E d) (D : Data d) : BlockScore.E d :=
  Village.score (fun t => (D.2 t).2) (fun t => (D.2 t).1-inner ℝ (D.2 t).2 b)

theorem score_eq (b : BlockScore.E d) (D : Data d) :
    score b D = cross D - toEuclideanCLM (𝕜:=ℝ) (gram D) b :=
  Village.scoreSub _ _ _

theorem gramPSD (D : Data d) : (gram D).PosSemidef := by
  unfold gram Village.gram
  apply Matrix.posSemidef_sum
  intro t _
  simpa using Matrix.posSemidef_vecMulVec_self_star ((D.2 t).2 : Fin d → ℝ)

private theorem measurable_data {F : Type*} [MeasurableSpace F] (f : Data d → F)
    (each : ∀ m : ℕ, Measurable (fun z : Fin m → ℝ × BlockScore.E d => f ⟨m,z⟩)) :
    Measurable f := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  exact each m hs

theorem measurable_gram : Measurable (@gram d) := by
  apply measurable_data
  intro m
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro k
  change Measurable (fun z : Fin m → ℝ × BlockScore.E d =>
      (∑ t, vecMulVec (z t).2.ofLp (z t).2.ofLp) j k)
  simp only [Matrix.sum_apply, vecMulVec_apply]
  apply Finset.measurable_fun_sum
  intro i _
  change Measurable (fun z : Fin m → ℝ × BlockScore.E d => (z i).2 j * (z i).2 k)
  fun_prop

theorem measurable_score (b : BlockScore.E d) : Measurable (score b) := by
  apply measurable_data
  intro m
  change Measurable (fun z : Fin m → ℝ × BlockScore.E d =>
    ∑ t, ((z t).1-inner ℝ (z t).2 b) • (z t).2)
  fun_prop

theorem measurable_cross : Measurable (@cross d) := by
  apply measurable_data
  intro m
  change Measurable (fun z : Fin m → ℝ × BlockScore.E d => ∑ t, (z t).1 • (z t).2)
  fun_prop

/-- Different measurable preprocessing can be used in each block. The raw
records may live on different spaces and have different distributions. -/
theorem transformIndependent {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Fin g → Type*} [∀ i, MeasurableSpace (Z i)] {W : ∀ i, Ω → Z i}
    (ind : iIndepFun W P) (rows : ∀ i, Z i → Data d) (mRows : ∀ i, Measurable (rows i)) :
    iIndepFun (fun i w => rows i (W i w)) P := ind.comp rows mRows

end
end GenericML.ObservedBlocks
