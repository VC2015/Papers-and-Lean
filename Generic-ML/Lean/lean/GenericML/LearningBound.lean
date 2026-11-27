import GenericML.LearningExpectation
import GenericML.LearningRegression

open MeasureTheory Finset Set
namespace GenericML.Learning
noncomputable section

variable {X F : Type*} [MeasurableSpace X] [Nonempty F]

/-- The usual offset complexity. Both signs and observations are averaged.
At each realization the supremum is over the entire function class. -/
def offsetComplexity (μ : Measure X) (n : ℕ) (h : X→F→ℝ) (c : ℝ) : ℝ :=
  ∫ s : Sample n X, signIntegral n (fun e => ⨆ f, (∑ i, (signValue (e i)*h (s i) f -
    c*(h (s i) f)^2))/(n:ℝ)) ∂iid n μ

private theorem signIntegral_mul {n} (c:ℝ) (f : (Fin n→Bool)→ℝ) :
    signIntegral n (fun e=>c*f e) = c*signIntegral n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [signIntegral,ih (fun e=>f (Fin.cons true e)),ih (fun e=>f (Fin.cons false e))]; ring

private theorem scaledSup {a:Family F} (h:F→ℝ) {c:ℝ} (hc:0<c) (identity:∀f,a f=c*h f) :
    a.sup = c*(⨆ f,h f) := by
  have ub : ∀ f,h f ≤ a.sup/c := fun f => (le_div_iff₀ hc).2 (by
    rw [mul_comm,← identity f]; exact a.le_sup f)
  have bd : BddAbove (range h) := ⟨a.sup/c, by rintro _ ⟨f,rfl⟩; exact ub f⟩
  apply le_antisymm
  · exact a.sup_le (fun f=> (identity f).le.trans (mul_le_mul_of_nonneg_left (le_ciSup bd f) hc.le))
  · rw [mul_comm]
    exact (le_div_iff₀ hc).1 (ciSup_le ub)

namespace Regression
variable (r : Regression X F)

/-- These are the ordinary integrals used in the expectation bound, including
the two suprema over possibly uncountable classes. -/
structure Regular (μ:Measure X) (n:ℕ) (star:F) (fit:Sample n X→F) : Prop where
  ghost : Integrable (ghostProcess (r.a star) (r.q star) fit) ((iid n μ).prod (iid n μ))
  gap : Integrable (fun s=>r.gap μ star (fit s)) (iid n μ)
  lossSup : ∀ e, Integrable (fun s:Sample n X =>
    signedSup (offset (r.q star) s) (fun i=>r.a star (s i)) e) (iid n μ)
  linearSup : ∀ e, Integrable (fun s:Sample n X =>
    signedSup (offset (r.q star) s) (fun i=>r.lin star (s i)) e) (iid n μ)

private theorem scaledSigned {n} (hn:0<n) (hM:0<r.M) (star:F) (s:Sample n X) (e:Fin n→Bool) :
    signedSup (offset (r.q star) s) (fun i=>r.lin star (s i)) e =
      ((8*r.M)*(n:ℝ))*(⨆ f, (∑ i,(signValue (e i)*(r.pred (s i) f-r.pred (s i) star)-
        (8*r.M)⁻¹*(r.pred (s i) f-r.pred (s i) star)^2))/(n:ℝ)) := by
  let L := 8*r.M
  have hp : 0<L := mul_pos (by norm_num) hM
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  apply scaledSup _ (mul_pos hp hn')
  intro f
  simp only [Family.add_apply,offset,Family.neg_apply,total_apply,Family.smul_apply,q_apply,lin_apply]
  change -(∑ i,(r.pred (s i) f-r.pred (s i) star)^2)+
    (∑ i,signValue (e i)*(L*(r.pred (s i) f-r.pred (s i) star))) = _
  change _ = L*(n:ℝ)*((∑ i,(signValue (e i)*(r.pred (s i) f-r.pred (s i) star)-
           L⁻¹*(r.pred (s i) f-r.pred (s i) star)^2))/(n:ℝ))
  rw [mul_assoc, mul_div_cancel₀ _ hn'.ne', Finset.mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  field_simp [hp.ne']
  ring

/-- The signed complexity integrand is integrable under the ordinary regularity
conditions of the learning theorem. -/
theorem integrableOffset (μ:Measure X) {n} (hn:0<n) (hM:0<r.M) (star:F)
    (fit:Sample n X→F) (regular:r.Regular μ n star fit) :
    Integrable (fun s:Sample n X=>signIntegral n (fun e=>⨆ f,
      (∑ i,(signValue (e i)*(r.pred (s i) f-r.pred (s i) star)-
        (8*r.M)⁻¹*(r.pred (s i) f-r.pred (s i) star)^2))/(n:ℝ))) (iid n μ) := by
  apply signIntegrable
  intro e
  have k := (regular.linearSup e).div_const ((8*r.M)*(n:ℝ))
  apply k.congr (ae_of_all _ (fun s=>?_))
  change signedSup _ _ e / ((8*r.M)*(n:ℝ)) = _
  rw [r.scaledSigned hn hM star s e]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  exact mul_div_cancel_left₀ _ (by positivity)

set_option maxHeartbeats 400000 in
/-- Expected excess risk for an empirical minimizer on a convex bounded class.
The ghost sample, sign-swap invariance, contraction and both projection bounds
are proved in the imported modules. No learning-rate inequality is a premise. -/
theorem nearOracle (μ : Measure X) [IsProbabilityMeasure μ] {n} (hn:0<n)
    (hM:0<r.M) (star:F) (fit:Sample n X→F)
    (population:∀ f,r.risk μ star ≤ r.risk μ f)
    (empirical:∀ s f,(∑ i,r.loss (s i) (fit s)) ≤ ∑ i,r.loss (s i) f)
    (regular:r.Regular μ n star fit) :
    (∫ s,r.gap μ star (fit s) ∂iid n μ) ≤
      (16*r.M)*offsetComplexity μ n (fun x f=>r.pred x f-r.pred x star) (8*r.M)⁻¹ := by
  have train (s:Sample n X) :
      (∑ i,r.q star (s i) (fit s)) ≤ -(∑ i,r.a star (s i) (fit s))/2 := by
    have h := r.trainProjection s (fit s) star (empirical s)
    simp only [a_apply,← Finset.mul_sum,sum_sub_distrib]
    linarith
  have base := offsetERM μ (r.a star) (r.q star) (r.lin star) fit (r.gap μ star)
    (r.integrableA μ star) (r.integrableQ μ star) (fun x f=>sq_nonneg _)
    (fun f=>r.projection μ star f population) (r.integralA μ star) train
    (fun x f g=>r.contraction star f g x) regular.ghost regular.gap regular.lossSup regular.linearSup
  have scale (s:Sample n X) :
      signAverage (offset (r.q star) s) (List.ofFn (fun i=>r.lin star (s i))) =
      ((8*r.M)*(n:ℝ))*signIntegral n (fun e=>⨆ f, (∑ i,(signValue (e i)*(r.pred (s i) f-r.pred (s i) star)-
        (8*r.M)⁻¹*(r.pred (s i) f-r.pred (s i) star)^2))/(n:ℝ)) := by
    rw [← signIntegral_eq_average,← signIntegral_mul]
    exact congrArg (signIntegral n) (funext (r.scaledSigned hn hM star s))
  have moment : (∫ s,signAverage (offset (r.q star) s) (List.ofFn (fun i=>r.lin star (s i))) ∂iid n μ) =
      (8*r.M*(n:ℝ))*offsetComplexity μ n (fun x f=>r.pred x f - r.pred x star) (8*r.M)⁻¹ := by
    simp_rw [scale]
    exact integral_const_mul _ _
  rw [moment] at base
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_left hn').mp
  calc
    _ ≤ _ := base
    _ = _ := by ring

end Regression
end
end GenericML.Learning
