import GenericMLGaussian.GaussianOLSMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Thickening

/-! The statistic in Lemma D.1 uses the fitted regression, including the
sample normal equation. Singular sample Grams can be assigned any estimate
because their probability vanishes uniformly on the population class. -/
open MeasureTheory ProbabilityTheory Matrix Finset Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace GenericML.GaussianOLS
open GaussianOLSMoments
noncomputable section
variable {d n : ℕ} {Ω : Type*}

def rawScore (b : Fin d → ℝ) (w : Obs d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((w.1 - dotProduct w.2 b) • w.2)

theorem scoreMeanIdentity (W : Fin n → Ω → Obs d) (ω : Ω) (b : Fin d → ℝ) :
    (n:ℝ)⁻¹ • (∑ k, ((W k ω).1 - dotProduct (W k ω).2 b) • (W k ω).2) =
    cross (empirical n W ω) - gram (empirical n W ω) *ᵥ b := by
  classical
  ext i
  rw [Pi.sub_apply, empirical_formula_cross]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    empirical_formula_gram, div_eq_inv_mul]
  have exchange : (∑ j, ((n:ℝ)⁻¹ * ∑ k, (W k ω).2 i * (W k ω).2 j) * b j) =
      (n:ℝ)⁻¹ * ∑ k, (∑ j, (W k ω).2 j * b j) * (W k ω).2 i := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [exchange, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem sampleFitIdentity (W : Fin n → Ω → Obs d) (ω : Ω) (b : Fin d → ℝ)
    (reg : (gram (empirical n W ω)).det ≠ 0) :
    Real.sqrt n • (fit (empirical n W ω)-b) =
      (gram (empirical n W ω))⁻¹ *ᵥ
        ((Real.sqrt n)⁻¹ • ∑ k, ((W k ω).1 - dotProduct (W k ω).2 b) • (W k ω).2) := by
  let Q := gram (empirical n W ω)
  have idb : Q⁻¹ *ᵥ (Q *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ reg.isUnit, Matrix.one_mulVec]
  have h := congrArg (fun v => Q⁻¹ *ᵥ v) (scoreMeanIdentity W ω b)
  change _ = Q⁻¹ *ᵥ (cross (empirical n W ω) - Q *ᵥ b) at h
  rw [Matrix.mulVec_sub, idb] at h
  change Real.sqrt n • (Q⁻¹ *ᵥ cross (empirical n W ω) - b) = _
  rw [← h, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul]
  congr 1
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    field_simp [hpos.ne', (Real.sqrt_pos.2 hpos).ne']
    nlinarith [Real.sq_sqrt hpos.le]

end
end GenericML.GaussianOLS
