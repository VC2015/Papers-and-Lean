import GenericMLGaussian.CharacteristicTaylor
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Gaussian.Multivariate
/-! Weak Gaussian approximation for row-i.i.d. triangular arrays. The row
distributions and probability spaces may vary. The argument first controls
the characteristic function of one summand, uniformly over the rows. -/
open MeasureTheory ProbabilityTheory Filter Complex Asymptotics
open scoped Topology RealInnerProductSpace
namespace GenericMLGaussian
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A row law is explicit at n=0 as well. For nonempty rows it equals the common
distribution of the observations, by the row-identical distribution hypothesis. -/
theorem triangularIIDWeak {Ω Υ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Υ n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ν : ∀ n, Measure (Υ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : ∀ n, Fin n → Ω n → E) (Y : ∀ n, Υ n → E)
    (indep : ∀ n, iIndepFun (X n) (P n)) (ident : ∀ n i, IdentDistrib (X n i) (Y n) (P n) (ν n))
    (m2 : ∀ n, MemLp (Y n) 2 (ν n))
    (center : ∀ n (t : E), (∫ ω, ⟪Y n ω,t⟫ ∂ν n)=0)
    (isotropic : ∀ n (t : E), (∫ ω, ⟪Y n ω,t⟫^2 ∂ν n)=‖t‖^2)
    {η B : ℝ} (hη : 0<η) (hη' : η≤1)
    (hi : ∀ n, Integrable (fun ω => ‖Y n ω‖^(2+η)) (ν n))
    (bound : ∀ n, (∫ ω, ‖Y n ω‖^(2+η) ∂ν n) ≤ B) :
    let law : ℕ → ProbabilityMeasure E := fun n => (⟨(P n).map (fun ω => (Real.sqrt n)⁻¹ • ∑ i, X n i ω),
       Measure.isProbabilityMeasure_map
        ((Finset.aemeasurable_fun_sum _ (fun i _ => (ident n i).aemeasurable_fst)).const_smul _)⟩ :
        ProbabilityMeasure E)
    Tendsto (β := ProbabilityMeasure E) law atTop (𝓝 (⟨stdGaussian E, inferInstance⟩ : ProbabilityMeasure E)) := by
  intro law
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
  intro t
  let proj (n : ℕ) (ω : Υ n) := ⟪Y n ω,t⟫
  have ip (n : ℕ) : MemLp (proj n) 2 (ν n) := (m2 n).inner_const t
  have point (n : ℕ) (ω : Υ n) : |proj n ω|^(2+η) ≤ ‖t‖^(2+η) * ‖Y n ω‖^(2+η) := by
    rw [mul_comm, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) (by linarith)
  have int (n : ℕ) : Integrable (fun ω => |proj n ω|^(2+η)) (ν n) := by
    apply ((hi n).const_mul (‖t‖^(2+η))).mono'
    · have h := (ip n).aestronglyMeasurable.aemeasurable
      have hpos : 0 ≤ 2+η := by linarith
      fun_prop
    · exact Eventually.of_forall (fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using point n ω)
  have bp (n : ℕ) : (∫ ω, |proj n ω|^(2+η) ∂ν n) ≤ ‖t‖^(2+η)*B := by
    have H := integral_mono (int n) ((hi n).const_mul (‖t‖^(2+η))) (point n)
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (bound n) (Real.rpow_nonneg (norm_nonneg _) _))
  have scalar := triangularCharLimit ν proj ip (fun n => center n t) (fun n => isotropic n t)
    hη hη' int bp
  have one (n : ℕ) (i : Fin n) : charFun ((P n).map (X n i)) ((Real.sqrt n)⁻¹ • t) =
      ∫ ω, Complex.exp ((((Real.sqrt n)⁻¹ * proj n ω):ℝ)*I) ∂ν n := by
    rw [(ident n i).map_eq, charFun_apply, integral_map (m2 n).aestronglyMeasurable.aemeasurable
      (by fun_prop)]
    simp only [proj, real_inner_smul_right]
  have rows (n : ℕ) : charFun (law n : Measure E) t =
      (∫ ω, Complex.exp ((((Real.sqrt n)⁻¹ * proj n ω):ℝ)*I) ∂ν n)^n := by
    change charFun ((P n).map (fun ω => (Real.sqrt n)⁻¹ • ∑ i,X n i ω)) t = _
    rw [charFun_map_smul_comp (Finset.aemeasurable_fun_sum _ (fun i _ => (ident n i).aemeasurable_fst)),
      (indep n).charFun_map_fun_sum_eq_prod (fun i => (ident n i).aemeasurable_fst)]
    simp only [Finset.prod_apply, one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change Tendsto (fun n => charFun (law n : Measure E) t) atTop (𝓝 (charFun (stdGaussian E) t))
  simp_rw [rows, charFun_stdGaussian]
  simpa only [ofReal_pow] using scalar

end
end GenericMLGaussian
