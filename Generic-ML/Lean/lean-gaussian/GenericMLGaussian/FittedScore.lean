import GenericMLGaussian.GaussianOLSMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Moments of the fitted population residual score.  The finite-dimensional
normal equation gives centering, and the population residual sandwich gives
its coordinate second moments. -/
open MeasureTheory Matrix Finset
open scoped RealInnerProductSpace
namespace GenericML.GaussianOLS
open GaussianOLSMoments
noncomputable section
variable {d : ℕ}
private abbrev xx (i : Fin d) : Atom d := some (some i)
private abbrev yy : Atom d := some none
variable (P : Measure (Obs d)) [IsProbabilityMeasure P]

/-- The population score vanishes at the coefficient solving the Gram
equation. Every exchange with the integral uses an integrable monomial. -/
theorem populationScoreMean {δ : ℝ} (hδ : 0<δ) (iw : Integrable (weight δ) P)
    (hQ : (gram (population P)).det ≠ 0) (i : Fin d) :
    (∫ w : Obs d, (w.1-dotProduct w.2 (fit (population P)))*w.2 i ∂P)=0 := by
  let b := fit (population P)
  let Q := gram (population P)
  have eqn : Q *ᵥ b = cross (population P) := by
    change Q *ᵥ (Q⁻¹ *ᵥ cross (population P)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hQ.isUnit,Matrix.one_mulVec]
  have ij (j : Fin d) : Integrable (fun w : Obs d => w.2 i*w.2 j) P := by
    have hh := integrable_monomial P hδ iw ![some (some i),some (some j),none,none]
    change Integrable (fun w => monomial _ w) P at hh
    simpa [monomial,Fin.prod_univ_four,factor,xx,yy] using hh
  have iy : Integrable (fun w : Obs d => w.2 i*w.1) P := by
    have hh := integrable_monomial P hδ iw ![some (some i),some none,none,none]
    change Integrable (fun w => monomial _ w) P at hh
    simpa [monomial,Fin.prod_univ_four,factor,xx,yy] using hh
  have point (w : Obs d) : (w.1-dotProduct w.2 b)*w.2 i =
      w.2 i*w.1 - ∑ j, (w.2 i*w.2 j)*b j := by
    simp only [dotProduct,sub_mul,Finset.sum_mul]
    ring_nf
  change (∫ w : Obs d, (w.1-dotProduct w.2 b)*w.2 i ∂P)=0
  simp_rw [point]
  rw [integral_sub iy (integrable_finsetSum _ fun j _ => (ij j).mul_const (b j)),
    integral_finsetSum _ (fun j _ => (ij j).mul_const (b j)), ← population_formula_cross]
  simp_rw [integral_mul_const, ← population_formula_gram]
  exact sub_eq_zero.mpr (congrFun eqn i).symm

theorem populationScoreMeat {δ : ℝ} (hδ : 0<δ) (iw : Integrable (weight δ) P)
    (b : Fin d → ℝ) (i j : Fin d) :
    (∫ w : Obs d, ((w.1-dotProduct w.2 b)*w.2 i)*((w.1-dotProduct w.2 b)*w.2 j) ∂P) =
      meat (population P) b i j := by
  rw [population_meat P hδ iw]
  apply integral_congr_ae
  exact ae_of_all _ (fun w => by ring)

/-- Coordinate evaluation identifies the vector E[YX] in the Euclidean
coefficient bound with the cross moment defining the fitted coefficient. -/
theorem populationCrossVector {δ : ℝ} (hδ : 0<δ) (iw : Integrable (weight δ) P) :
    (∫ w : Obs d, w.1 • (WithLp.toLp 2 w.2 : EuclideanSpace ℝ (Fin d)) ∂P) =
      WithLp.toLp 2 (cross (population P)) := by
  have ic (i : Fin d) : Integrable (fun w : Obs d => w.1*w.2 i) P := by
    have hh := integrable_monomial P hδ iw ![some (some i),some none,none,none]
    change Integrable (fun w => monomial _ w) P at hh
    simpa [monomial,Fin.prod_univ_four,factor,mul_comm] using hh
  ext i
  rw [eval_integral_piLp (fun j => ic j)]
  change (∫ w : Obs d,w.1*w.2 i ∂P) = cross (population P) i
  rw [population_formula_cross]
  exact integral_congr_ae (ae_of_all _ (fun w => mul_comm _ _))

end
end GenericML.GaussianOLS
