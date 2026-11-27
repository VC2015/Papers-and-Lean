import GenericMLGaussian.RevisedD1Moments
import GenericMLGaussian.BlockScoreDefinitions
import GenericMLGaussian.BlockMatrices

/-! On each regular training realization the evaluation row is an iid product.
Every observation is one block. The population drift therefore vanishes, and
the block normal equations give the empirical OLS coefficient. -/
open Filter Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace GenericML.RevisedD1
open GaussianOLS GaussianOLSMoments MatrixStudentization
noncomputable section
variable {d n : ℕ}

instance sampleProb (P : Measure (Obs d)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (sampleLaw n P) := by
  unfold sampleLaw
  infer_instance

def K (i : Fin n) (w : rowSample d n) := rowGram (w i)
def U (b : Fin d → ℝ) (i : Fin n) (w : rowSample d n) := rawScore b (w i)
def delta (b : Fin d → ℝ) (w : rowSample d n) : Eucl d :=
  WithLp.toLp 2 (fit (empirical n (fun j w => w j) w) - b)

theorem coordinateLaw (P : Measure (Obs d)) [IsProbabilityMeasure P] (i : Fin n) :
    IdentDistrib (fun w : rowSample d n => w i) id (sampleLaw n P) P :=
  ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, by
    rw [Measure.map_id]
    exact (measurePreserving_eval (fun _ : Fin n => P) i).map_eq⟩

theorem observeLaw (P : Measure (Obs d)) [IsProbabilityMeasure P] (i : Fin n)
    {F : Type*} [MeasurableSpace F] (f : Obs d → F) (mf : Measurable f) :
    IdentDistrib (fun w : rowSample d n => f (w i)) f (sampleLaw n P) P :=
  (coordinateLaw P i).comp mf

theorem observeIndep (P : Measure (Obs d)) [IsProbabilityMeasure P] {F : Type*} [MeasurableSpace F]
    (f : Obs d → F) (mf : Measurable f) :
    iIndepFun (fun (i : Fin n) (w : rowSample d n) => f (w i)) (sampleLaw n P) :=
  iIndepFun_pi (fun _ => mf.aemeasurable)

theorem gramSample (w : rowSample d n) : BlockSandwich.empGram K w = (GaussianOLS.samplePair w).1 := by
  ext i j
  exact (empirical_formula_gram (fun k (w : rowSample d n) => w k) w i j).symm

theorem fitIdentity (b : Fin d → ℝ) (w : rowSample d n) (reg : (BlockSandwich.empGram K w).det ≠ 0) :
    Real.sqrt n • delta b w = toEuclideanCLM (𝕜:=ℝ) (BlockSandwich.empGram K w)⁻¹
      (BlockScore.normalizedSum (U b) w) := by
  rw [gramSample] at reg ⊢
  have h := congrArg (WithLp.toLp 2) (sampleFitIdentity (fun j (z : rowSample d n) => z j) w b reg)
  simpa only [delta,GaussianOLS.samplePair,estimatedPair,BlockScore.normalizedSum,U,rawScore,WithLp.toLp_smul,
    WithLp.toLp_sum, ← toEuclideanCLM_toLp] using h

theorem fittedScore (b : Fin d → ℝ) (i : Fin n) (w : rowSample d n) :
    U b i w - toEuclideanCLM (𝕜:=ℝ) (K i w) (delta b w) =
      rawScore (fit (empirical n (fun j z => z j) w)) (w i) := by
  rw [K,rowGram_action]
  ext j
  change ((w i).1 - (w i).2 ⬝ᵥ b) * (w i).2 j -
    ((w i).2 ⬝ᵥ (fit (empirical n (fun k z => z k) w)-b))*(w i).2 j =
    ((w i).1 - (w i).2 ⬝ᵥ _) * (w i).2 j
  rw [dotProduct_sub]
  ring

theorem meatSample (b : Fin d → ℝ) (w : rowSample d n) :
    BlockSandwich.fittedMeat K (U b) (delta b) w = (GaussianOLS.samplePair w).2 := by
  ext i j
  change (∑ k, BlockSandwich.outer (U b k w - toEuclideanCLM (𝕜:=ℝ) (K k w) (delta b w)) i j) /
      (n:ℝ) = meat (empirical n (fun k z => z k) w) _ i j
  simp_rw [fittedScore]
  rw [empirical_meat]
  congr 1
  apply sum_congr rfl
  intro k _
  let t := fit (empirical n (fun j (z : rowSample d n) => z j) w)
  change (((w k).1 - (w k).2 ⬝ᵥ t)*(w k).2 i) * (((w k).1 - (w k).2 ⬝ᵥ t)*(w k).2 j) =
    ((w k).1 - (w k).2 ⬝ᵥ t)^2*(w k).2 i*(w k).2 j
  ring

theorem meanZero {c C : ℝ} (r : RegularLaw d c C) (i : Fin n) :
    BlockScore.meanScore (sampleLaw n r.law) (U r.beta) i = 0 :=
  (observeLaw r.law i (rawScore r.beta) (score_continuous _).measurable).integral_eq.trans r.normal

theorem driftZero {c C : ℝ} (r : RegularLaw d c C) (n : ℕ) :
    BlockScore.drift (sampleLaw n r.law) (U r.beta) = 0 := by
  ext i j
  simp [BlockScore.drift,meanZero]

theorem gramPopulation {c C : ℝ} (r : RegularLaw d c C) (hn : 0 < n) :
    BlockSandwich.popGram (sampleLaw n r.law) K = (populationPair r.law r.beta).1 := by
  ext a b
  have eqn (i : Fin n) :
      (∫ w, K i w a b ∂sampleLaw n r.law) = ∫ z, z.2 a*z.2 b ∂r.law :=
    (observeLaw _ i _ (((measurable_pi_apply a).comp measurable_snd).mul
      ((measurable_pi_apply b).comp measurable_snd))).integral_eq
  simp only [BlockSandwich.popGram,eqn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = ∫ z, z.2 a*z.2 b ∂r.law
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']

theorem covariancePopulation {c C : ℝ} (r : RegularLaw d c C) (hn : 0 < n) :
    BlockScore.blockCov (sampleLaw n r.law) (U r.beta) = (populationPair r.law r.beta).2 := by
  ext a b
  change (∑ i, ∫ w, (BlockScore.centered _ _ i w) a * (BlockScore.centered _ _ i w) b ∂_) / _ = _
  simp only [BlockScore.centered,meanZero,sub_zero]
  have coord (j : Fin d) : Measurable (fun z : Obs d => (rawScore r.beta z) j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (score_continuous _).measurable
  have eqn (i : Fin n) :
      (∫ w, U r.beta i w a * U r.beta i w b ∂sampleLaw n r.law) =
        ∫ z, rawScore r.beta z a * rawScore r.beta z b ∂r.law :=
    (observeLaw _ i _ ((coord a).mul (coord b))).integral_eq
  simp only [eqn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = ∫ z, rawScore r.beta z a * rawScore r.beta z b ∂r.law
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']

end
end GenericML.RevisedD1
