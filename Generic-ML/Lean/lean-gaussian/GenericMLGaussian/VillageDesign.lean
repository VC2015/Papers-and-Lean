import GenericMLGaussian.GramBounds
import GenericMLGaussian.ScoreCovariance
import Mathlib.Analysis.MeanInequalities

/-! Primitive village calculations on one conditional law, after fixing the
weighted design. Missing months are padded by zero regressors and responses.
Dependence between months of the same village is unrestricted. -/
open Finset Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
namespace GenericML.Village
open GenericML.MatrixStudentization
noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def score {d m : ℕ} (x : Fin m → E d) (e : Fin m → ℝ) : E d :=
  ∑ t, e t • x t

def gram {d m : ℕ} (x : Fin m → E d) : Mat d :=
  ∑ t, Matrix.vecMulVec (x t : Fin d → ℝ) (x t : Fin d → ℝ)

/-- The action of the Gram matrix is the sum of the rowwise rank-one actions. -/
theorem gramAction {d m : ℕ} (x : Fin m → E d) (v : E d) :
    toEuclideanCLM (𝕜 := ℝ) (gram x) v = score x (fun t => (inner ℝ (x t) v)) := by
  ext i
  change (gram x *ᵥ WithLp.ofLp v) i = _
  simp only [gram,Matrix.sum_mulVec,Finset.sum_apply,vecMulVec_mulVec,Pi.smul_apply]
  simp [score, PiLp.inner_apply, RCLike.inner_apply, dotProduct,
    mul_comm]

theorem gramNorm {d m : ℕ} (x : Fin m → E d) {B : ℝ} (h : ∀ t, ‖x t‖ ≤ B) :
    ‖toEuclideanCLM (𝕜 := ℝ) (gram x)‖ ≤ (m:ℝ)*B^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [gramAction, score]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t : Fin m, B^2 * ‖v‖ := by
      apply sum_le_sum
      intro t _
      rw [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ (‖x t‖*‖v‖)*‖x t‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖x t‖^2*‖v‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h t) 2) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem scoreSub {d m : ℕ} (x : Fin m → E d) (e : Fin m → ℝ) (v : E d) :
    score x (fun t => e t - (inner ℝ (x t) v)) =
      score x e - toEuclideanCLM (𝕜 := ℝ) (gram x) v := by
  simp [gramAction, score, sub_smul, sum_sub_distrib]

theorem continuous_score {d m : ℕ} (x : Fin m → E d) : Continuous (score x) := by
  unfold score
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem meanScore {d m : ℕ} (x : Fin m → E d) (e : Ω → Fin m → ℝ)
    (hi : ∀ t, Integrable (fun w => e w t) P) :
    (∫ w, score x (e w) ∂P) = score x (fun t => ∫ w, e w t ∂P) := by
  simp only [score]
  rw [integral_finsetSum _ (fun t _ => (hi t).smul_const (x t))]
  simp_rw [integral_smul_const]

/-- A bound on the number of months and rowwise third moments gives a uniform
third moment for a whole village, without a restriction on within-village dependence. -/
theorem scoreMoment {d m : ℕ} (x : Fin m → E d) (e : Ω → Fin m → ℝ) {B C : ℝ}
    (hB : 0 ≤ B) (hx : ∀ t, ‖x t‖ ≤ B) (me : Measurable e)
    (hi : ∀ t, Integrable (fun w => |e w t|^3) P)
    (hC : ∀ t, (∫ w, |e w t|^3 ∂P) ≤ C) :
    Integrable (fun w => ‖score x (e w)‖^3) P ∧
    (∫ w, ‖score x (e w)‖^3 ∂P) ≤ (m:ℝ)^3*B^3*C := by
  let M := (m:ℝ)^2*B^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have point (w : Ω) : ‖score x (e w)‖^3 ≤ M * ∑ t, |e w t|^3 := by
    have sumBound : ‖score x (e w)‖ ≤ ∑ t, |e w t| * B := by
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun t _ => by simpa [norm_smul] using
        (mul_le_mul_of_nonneg_left (hx t) (abs_nonneg (e w t)))
    rw [← sum_mul] at sumBound
    have jens := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ (f := fun t => |e w t|)
      (p := (3:ℝ)) (by norm_num) (fun t _ => abs_nonneg _)
    norm_num at jens
    calc
      _ ≤ ((∑ t, |e w t|)*B)^3 := pow_le_pow_left₀ (norm_nonneg _) sumBound 3
      _ = (∑ t, |e w t|)^3*B^3 := mul_pow _ _ _
      _ ≤ _ := by
        dsimp [M]
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right jens (by positivity)
  have im := (integrable_finsetSum univ (fun t _ => hi t)).const_mul M
  have iscor : Integrable (fun w => ‖score x (e w)‖^3) P := im.mono'
    ((((continuous_score x).measurable.comp me).norm.pow_const (3:ℕ)).aestronglyMeasurable)
    (.of_forall fun w => by simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)] using point w)
  refine ⟨iscor,(integral_mono iscor im point).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => hi t)]
  have hc := sum_le_sum (s := univ) (fun t _ => hC t)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  calc
    _ ≤ M*((m:ℝ)*C) := mul_le_mul_of_nonneg_left hc hM
    _ = _ := by dsimp [M]; ring

/-- Independent village outcome vectors induce independent village scores,
even for a different design in each village. -/
theorem independentScores {d g m : ℕ} (x : Fin g → Fin m → E d)
    (e : Fin g → Ω → Fin m → ℝ) (hi : iIndepFun e P) :
    iIndepFun (fun v w => score (x v) (e v w)) P := by
  exact hi.comp (fun v => score (x v)) (fun v => (continuous_score (x v)).measurable)

end
end GenericML.Village
