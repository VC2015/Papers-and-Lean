import GenericMLGaussian.RevisedD1Sample
import GenericMLGaussian.BlockModel

/-! Specialization of independent blocks to singleton iid evaluation rows. -/
open Filter Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.RevisedD1
open GaussianOLS GaussianOLSMoments MatrixStudentization
noncomputable section
variable {d n : ℕ} {c C : ℝ}

private theorem iidMoment (P : Measure (Obs d)) [IsProbabilityMeasure P] (hn : 0 < n)
    (f : Obs d → ℝ) (mf : Measurable f) :
    (∑ i : Fin n, ∫ w : rowSample d n, f (w i) ∂sampleLaw n P)/(n:ℝ) = ∫ w, f w ∂P := by
  have eqn (i : Fin n) := (observeLaw P i f mf).integral_eq
  simp_rw [eqn]
  simp [nsmul_eq_mul, show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']

private theorem rowGram_measurable : Measurable (@rowGram d) :=
  measurable_pi_lambda _ (fun i => measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_snd))

def iidRow (r : RegularLaw d c C) (hC : 0 ≤ C) (hn : 0 < n) :
    BlockPaper.Row d c (max C (C*C)) where
  Ω := rowSample d n
  g := n
  pos := hn
  P := sampleLaw n r.law
  K := K
  U := U r.beta
  delta := delta r.beta
  mK := fun i => rowGram_measurable.comp (measurable_pi_apply i)
  mU := fun i => (score_continuous _).measurable.comp (measurable_pi_apply i)
  indepK := fun i j h => (observeIndep r.law rowGram rowGram_measurable).indepFun h
  indepU := observeIndep _ _ (score_continuous _).measurable
  gramPSD := fun i w => by
    simpa only [K,rowGram,star_trivial] using Matrix.posSemidef_vecMulVec_self_star (w i).2
  iK := fun i => (observeLaw _ i _ (gramOp_continuous.measurable.pow_const (3/2:ℝ))).integrable_iff.2
    (gramMoment r hC).1
  uLp := fun i => (observeLaw _ i _ (score_continuous _).measurable).memLp_iff.2 (scoreMemLp r hC)
  gramMom := by
    change (∑ i : Fin n, ∫ w, ‖toEuclideanCLM (𝕜:=ℝ) (rowGram (w i))‖^(3/2:ℝ) ∂sampleLaw n r.law)/(n:ℝ) ≤ _
    exact (iidMoment _ hn _ (gramOp_continuous.measurable.pow_const (3/2:ℝ))).le.trans
      ((gramMoment r hC).2.trans (le_max_left _ _))
  scoreMom := by
    change (∑ i : Fin n, ∫ w, ‖rawScore r.beta (w i)‖^3 ∂sampleLaw n r.law)/(n:ℝ) ≤ _
    exact (iidMoment _ hn _ ((score_continuous _).norm.pow 3).measurable).le.trans
      ((scoreMoment r hC).2.trans (le_max_right _ _))
  zero := by simp [meanZero]
  gramLower := by rw [gramPopulation r hn]; exact r.gramLower
  covLower := by rw [covariancePopulation r hn]; exact r.meatLower
  fit := fitIdentity r.beta

theorem iidDrift (r : RegularLaw d c C) (hC : 0 ≤ C) (hn : 0 < n) :
    (iidRow r hC hn).driftSize = 0 := by
  change BlockSandwich.opSize (BlockScore.drift (sampleLaw n r.law) (U r.beta)) = 0
  simp [driftZero,BlockSandwich.opSize]

theorem iidPopPair (r : RegularLaw d c C) (hC : 0 ≤ C) (hn : 0 < n) :
    (iidRow r hC hn).popPair = populationPair r.law r.beta :=
  Prod.ext (gramPopulation r hn) (covariancePopulation r hn)

theorem iidSamplePair (r : RegularLaw d c C) (hC : 0 ≤ C) (hn : 0 < n) (w : rowSample d n) :
    (iidRow r hC hn).samplePair w = GaussianOLS.samplePair w :=
  Prod.ext (gramSample w) (meatSample r.beta w)

/-- The covariance is formed by integrating the population residual score or
by inserting the fitted residuals into the empirical sandwich. -/
def statistic (r : RegularLaw d c C) (feasible : Bool) (w : rowSample d n) :=
  BlockFit.statistic feasible (populationPair r.law r.beta) (GaussianOLS.samplePair w) n (delta r.beta w)

def covarianceError (r : RegularLaw d c C) (w : rowSample d n) : ℝ :=
  dist (1 : Mat d) (sandwich (GaussianOLS.samplePair w) * (sandwich (populationPair r.law r.beta))⁻¹)

theorem iidStatistic (r : RegularLaw d c C) (hC : 0 ≤ C) (hn : 0 < n) (feasible : Bool)
    (w : rowSample d n) : (iidRow r hC hn).statistic feasible w = statistic r feasible w := by
  unfold BlockPaper.Row.statistic statistic
  rw [iidPopPair,iidSamplePair]
  rfl

theorem iidCovError (r : RegularLaw d c C) (hC : 0 ≤ C) (hn : 0 < n) (w : rowSample d n) :
    (iidRow r hC hn).covError true w = covarianceError r w := by
  simp [BlockPaper.Row.covError,iidPopPair,iidSamplePair,covarianceError]

end
end GenericML.RevisedD1
