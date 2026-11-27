import GenericML.LearningBound
namespace GenericML.Learning
open MeasureTheory Finset
noncomputable section
variable {X F : Type*} [MeasurableSpace X] [Nonempty F]

private theorem boundedSup (a:Family F) (f0:F) (C:ℝ) (h:∀ f,|a f| ≤ C) : |a.sup| ≤ C := by
  rw [abs_le]
  exact ⟨(abs_le.mp (h f0)).1.trans (a.le_sup f0), a.sup_le (fun f=>(abs_le.mp (h f)).2)⟩

omit [MeasurableSpace X] in
private theorem boundedSigned {n} (t q:X→Family F) (s:Sample n X) (e:Fin n→Bool) (star:F)
    {T Q:ℝ} (ht:∀ x f,|t x f| ≤ T) (hq:∀ x f, |q x f| ≤ Q) :
    |signedSup (offset q s) (fun i=>t (s i)) e| ≤ (n:ℝ)*(T+Q) := by
  apply boundedSup _ star
  intro f
  simp only [Family.add_apply,offset,Family.neg_apply,total_apply,Family.smul_apply]
  have sgn (i:Fin n) : |signValue (e i)| = 1 := by cases h:e i <;> simp [signValue,h]
  have h1 := (abs_sum_le_sum_abs (fun i=>q (s i) f) univ).trans
    (sum_le_sum (s:=univ) (fun i _=>hq (s i) f))
  have h2 := (abs_sum_le_sum_abs (fun i=>signValue (e i)*t (s i) f) univ).trans
    (sum_le_sum (s:=univ) (fun i _=>(by simpa only [abs_mul,sgn,one_mul] using ht (s i) f :
      |signValue (e i)*t (s i) f| ≤ T)))
  rw [abs_le] at h1 h2 ⊢
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  constructor <;> nlinarith

private theorem integrableOfBound {D:Type*} [MeasurableSpace D] {P:Measure D} [IsFiniteMeasure P]
    {f:D→ℝ} (meas : AEStronglyMeasurable f P) (C:ℝ) (bound:∀ d, |f d|≤C) : Integrable f P :=
  (integrable_const C).mono' meas (.of_forall (fun d=>by simpa only [Real.norm_eq_abs] using bound d))

namespace Regression
/-- Under boundedness, the regularity of the fit and signed suprema needed by
the ERM theorem reduces to measurability, including for uncountable classes. -/
theorem regularOfMeasurable (r:Regression X F) (μ:Measure X) [IsProbabilityMeasure μ]
    {n} (star:F) (fit:Sample n X→F)
    (mghost : AEStronglyMeasurable (ghostProcess (r.a star) (r.q star) fit) ((iid n μ).prod (iid n μ)))
    (mgap : AEStronglyMeasurable (fun s=>r.gap μ star (fit s)) (iid n μ))
    (ma : ∀ e, AEStronglyMeasurable (fun s:Sample n X=>signedSup (offset (r.q star) s)
      (fun i=>r.a star (s i)) e) (iid n μ))
    (ml : ∀ e, AEStronglyMeasurable (fun s:Sample n X=>signedSup (offset (r.q star) s)
      (fun i=>r.lin star (s i)) e) (iid n μ)) : r.Regular μ n star fit := by
  let D := (2*r.M)^2
  have hl (x:X) (f:F) : 0 ≤ r.loss x f ∧ r.loss x f ≤ D := ⟨sq_nonneg _,r.lossBound x f⟩
  have ha (x:X) (f:F) : |r.a star x f| ≤ 2*D := by
    rw [a_apply,abs_le]; constructor <;> linarith [(hl x f).1,(hl x f).2,(hl x star).1,(hl x star).2]
  have hd (x:X) (f:F) : |r.pred x f-r.pred x star| ≤ 2*r.M := by
    have u:=abs_le.mp (r.boundPred x f); have v:=abs_le.mp (r.boundPred x star)
    apply abs_le.mpr; constructor <;> linarith
  have hq (x:X) (f:F) : |r.q star x f| ≤ D := by
    rw [q_apply,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd x f) 2
  have hlin (x:X) (f:F) : |r.lin star x f| ≤ |8*r.M| *(2*r.M) := by
    rw [lin_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (hd x f) (abs_nonneg _)
  refine ⟨integrableOfBound mghost ((n:ℝ)*(6*D)) ?_,integrableOfBound mgap D ?_,
    fun e=>integrableOfBound (ma e) _ (fun s=>boundedSigned _ _ s e star ha hq),
    fun e=>integrableOfBound (ml e) _ (fun s=>boundedSigned _ _ s e star hlin hq)⟩
  · intro z
    unfold ghostProcess
    apply (abs_sum_le_sum_abs _ _).trans
    have h (i:Fin n) :
        |(r.a star (z.1 i) (fit z.2)-r.q star (z.1 i) (fit z.2))-
          (r.a star (z.2 i) (fit z.2)+r.q star (z.2 i) (fit z.2))| ≤ 6*D := by
      have a:=abs_le.mp (ha (z.1 i) (fit z.2)); have b:=abs_le.mp (ha (z.2 i) (fit z.2))
      have c:=abs_le.mp (hq (z.1 i) (fit z.2)); have d:=abs_le.mp (hq (z.2 i) (fit z.2))
      apply abs_le.mpr; constructor <;> linarith
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _=>h i)
  · intro s
    have bounds (f:F) : 0≤r.risk μ f ∧ r.risk μ f≤D := by
      refine ⟨integral_nonneg (fun x=>(hl x f).1),?_⟩
      simpa using integral_mono (r.integrableLoss μ f) (integrable_const D) (fun x=>(hl x f).2)
    unfold gap; apply abs_le.mpr; constructor <;>
      linarith [(bounds (fit s)).1,(bounds (fit s)).2,(bounds star).1,(bounds star).2]

end Regression
end
end GenericML.Learning
