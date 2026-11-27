import GenericMLGaussian.OLSFit
import GenericMLGaussian.OLSStudentizedLaw

open MeasureTheory ProbabilityTheory Matrix Set Filter Finset
open scoped Topology MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace
namespace GenericML.GaussianOLS
open GaussianOLSMoments MatrixStudentization
noncomputable section

def coefficientStatistic {d n : ℕ} {Ω : Type*} (feasible : Bool) (P : Measure (Obs d))
    (W : Fin n → Ω → Obs d) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let m := population P
  let e := empirical n W ω
  let V := sandwich (if feasible then estimatedPair e else estimatedPair m)
  toEuclideanCLM (𝕜:=ℝ) (invRoot V)
    (WithLp.toLp 2 (Real.sqrt n • (fit e-fit m)))

theorem statistic_eq_score {d n : ℕ} {Ω : Type*} (b : Bool) (P : Measure (Obs d))
    (W : Fin n → Ω → Obs d) (ω : Ω) (reg : (gram (empirical n W ω)).det ≠ 0) :
    coefficientStatistic b P W ω =
      toEuclideanCLM (𝕜:=ℝ) (fittedMultiplier b (estimatedPair (population P))
        (estimatedPair (empirical n W ω)))
        ((Real.sqrt n)⁻¹ • ∑ k, rawScore (fit (population P)) (W k ω)) := by
  have h := congrArg (WithLp.toLp 2) (sampleFitIdentity W ω (fit (population P)) reg)
  simp only [← toEuclideanCLM_toLp, WithLp.toLp_smul, WithLp.toLp_sum] at h
  cases b <;>
    simp only [coefficientStatistic, Bool.false_eq_true, if_false, if_true, fittedMultiplier,
      multiplier, map_mul, mul_apply_eq_comp, WithLp.toLp_smul] <;>
    rw [h] <;> rfl

end
end GenericML.GaussianOLS
