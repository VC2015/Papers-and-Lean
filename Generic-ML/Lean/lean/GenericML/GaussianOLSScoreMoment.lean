import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform moment control for Z=A(X(Y-βX)). The operator A may contain
the inverse Gram and whitening factors; β is the population linear prediction.
The elementary product bound avoids assuming a third moment of Xε. -/
open MeasureTheory
namespace GenericML.GaussianOLSScoreMoment
noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def standardizedScore (A : E →L[ℝ] F) (β : E →L[ℝ] ℝ) (y : Ω → ℝ) (x : Ω → E) (w : Ω) : F :=
  A ((y w-β (x w)) • x w)

/-- A uniform bound on the (4+δ)-moments of X,Y gives one on the
(2+η)-moment of the OLS score whenever 0≤2η≤δ. -/
theorem standardizedScoreMoment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : E →L[ℝ] F) (β : E →L[ℝ] ℝ) (y : Ω → ℝ) (x : Ω → E)
    {a b η δ C : ℝ} (hA : ‖A‖ ≤ a) (hβ : ‖β‖ ≤ b) (hη : 0 ≤ η) (hδ : 2*η ≤ δ)
    (my : AEStronglyMeasurable y μ) (mx : AEStronglyMeasurable x μ)
    (iy : Integrable (fun w => |y w|^((4:ℝ)+δ)) μ)
    (ix : Integrable (fun w => ‖x w‖^((4:ℝ)+δ)) μ)
    (mom : (∫ w, |y w|^((4:ℝ)+δ) ∂μ) + (∫ w, ‖x w‖^((4:ℝ)+δ) ∂μ) ≤ C) :
    Integrable (fun w => ‖standardizedScore A β y x w‖^((2:ℝ)+η)) μ ∧
      (∫ w, ‖standardizedScore A β y x w‖^((2:ℝ)+η) ∂μ) ≤
        (a*(1+b))^((2:ℝ)+η) * (1+C) := by
  have apos : 0 ≤ a := (norm_nonneg _).trans hA
  have bpos : 0 ≤ b := (norm_nonneg _).trans hβ
  let K := (a*(1+b))^((2:ℝ)+η)
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  let maj := fun w => 1 + |y w|^((4:ℝ)+δ) + ‖x w‖^((4:ℝ)+δ)
  have iM : Integrable maj μ := ((integrable_const _).add iy).add ix
  have each (w : Ω) : ‖standardizedScore A β y x w‖^((2:ℝ)+η) ≤ K * maj w := by
    let m := max |y w| ‖x w‖
    have ym : |y w| ≤ m := le_max_left _ _
    have xm : ‖x w‖ ≤ m := le_max_right _ _
    have m0 : 0 ≤ m := (norm_nonneg _).trans xm
    have beth : |β (x w)| ≤ b*m := (β.le_opNorm _).trans
      (mul_le_mul hβ xm (norm_nonneg _) bpos)
    have residual : |y w-β (x w)| ≤ (1+b)*m := by
      linarith [abs_sub (y w) (β (x w)),ym,beth]
    have score : ‖standardizedScore A β y x w‖ ≤ a*(1+b)*m^2 := by
      apply (A.le_opNorm _).trans
      rw [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ a*(((1+b)*m)*m) := mul_le_mul hA
          (mul_le_mul residual xm (norm_nonneg _) (by positivity))
          (by positivity) apos
        _ = _ := by ring
    have powb := Real.rpow_le_rpow (norm_nonneg _) score (show 0 ≤ (2:ℝ)+η by linarith)
    rw [Real.mul_rpow (by positivity : 0≤a*(1+b)) (sq_nonneg _),
      ← Real.rpow_two m, ← Real.rpow_mul m0] at powb
    apply powb.trans
    apply mul_le_mul_of_nonneg_left _ hK
    change m ^ (2*(2+η)) ≤ 1 + |y w|^((4:ℝ)+δ) + ‖x w‖^((4:ℝ)+δ)
    by_cases hm : m ≤ 1
    · have pow1 := Real.rpow_le_rpow m0 hm (show 0≤2*(2+η) by linarith)
      rw [Real.one_rpow] at pow1
      linarith [Real.rpow_nonneg (abs_nonneg (y w)) (4+δ),Real.rpow_nonneg (norm_nonneg (x w)) (4+δ)]
    · have bigger := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hm))
        (show 2*(2+η) ≤ 4+δ by linarith)
      apply bigger.trans
      rcases le_total |y w| ‖x w‖ with h | h
      · rw [show m=‖x w‖ from max_eq_right h]
        linarith [Real.rpow_nonneg (abs_nonneg (y w)) (4+δ)]
      · rw [show m=|y w| from max_eq_left h]
        linarith [Real.rpow_nonneg (norm_nonneg (x w)) (4+δ)]
  have mscore : AEStronglyMeasurable (standardizedScore A β y x) μ :=
    A.continuous.comp_aestronglyMeasurable ((my.sub (β.continuous.comp_aestronglyMeasurable mx)).smul mx)
  have iZ : Integrable (fun w => ‖standardizedScore A β y x w‖^((2:ℝ)+η)) μ :=
    (iM.const_mul K).mono' (mscore.norm.aemeasurable.pow_const _).aestronglyMeasurable (by
      filter_upwards with w
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact each w)
  refine ⟨iZ,?_⟩
  have h := integral_mono iZ (iM.const_mul K) each
  rw [integral_const_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hK
  change (∫ w,1 + |y w|^(4+δ) + ‖x w‖^(4+δ) ∂μ) ≤ 1+C
  have hp : Integrable (fun w => 1+|y w|^(4+δ)) μ := (integrable_const _).add iy
  rw [integral_add hp ix, integral_add (integrable_const _) iy]
  simpa [add_assoc] using add_le_add_left mom 1

end
end GenericML.GaussianOLSScoreMoment
