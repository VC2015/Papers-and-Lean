import GenericML.LearningSwap
namespace GenericML.Learning
open MeasureTheory Set Function Finset
noncomputable section
variable {X F : Type*} [MeasurableSpace X] [Nonempty F]

/-- A coordinate of the product distribution has the original observation law. -/
theorem evalPreserving (μ:Measure X) [IsProbabilityMeasure μ] {n} (i:Fin n) :
    MeasurePreserving (fun s : Sample n X => s i) (iid n μ) μ := by
  classical
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change (iid n μ) (eval i ⁻¹' s) = μ s
  rw [← univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hij
    simp [Function.update_of_ne hij]
  · simp

private theorem integralTotals (μ:Measure X) [IsProbabilityMeasure μ] {n} (g:X→ℝ)
    (hg:Integrable g μ) :
    (∫ s:Sample n X, ∑ i,g (s i) ∂iid n μ) = (n:ℝ)*(∫ x,g x ∂μ) := by
  have equal (i : Fin n) : (∫ s:Sample n X,g (s i) ∂iid n μ) = ∫ x,g x ∂μ := by
    have h := evalPreserving μ i
    have hm : AEStronglyMeasurable g ((iid n μ).map (fun s=>s i)) := h.map_eq.symm ▸ hg.1
    simpa only [h.map_eq] using (integral_map h.measurable.aemeasurable hm).symm
  rw [integral_finset_sum]
  · simp [equal]
  · intro i _
    exact ((evalPreserving μ i).integrable_comp hg.1).2 hg

omit [Nonempty F] in
/-- Integrating out the independent ghost sample recovers the population loss
and squared distance at the data-dependent regression fit. -/
theorem expectedGhostLower (μ:Measure X) [IsProbabilityMeasure μ] {n}
    (a q : X→Family F) (fit : Sample n X→F) (riskGap:F→ℝ)
    (ia:∀ f,Integrable (fun x=>a x f) μ) (iq:∀ f,Integrable (fun x=>q x f) μ)
    (ipos:∀ x f,0 ≤ q x f)
    (population:∀ f, (∫ x,q x f ∂μ) ≤ riskGap f)
    (aRisk:∀ f,(∫ x,a x f ∂μ) = 2*riskGap f)
    (empirical:∀ s,(∑ i,q (s i) (fit s)) ≤ -(∑ i,a (s i) (fit s))/2)
    (ig:Integrable (ghostProcess a q fit) ((iid n μ).prod (iid n μ)))
    (ir:Integrable (fun s=>riskGap (fit s)) (iid n μ)) :
    (n:ℝ)*(∫ s,riskGap (fit s) ∂iid n μ) ≤
      ∫ z,ghostProcess a q fit z ∂(iid n μ).prod (iid n μ) := by
  let P := iid n μ
  have given (s:Sample n X) :
      (n:ℝ)*riskGap (fit s) ≤ (∫ g,ghostProcess a q fit (g,s) ∂P) := by
    let f := fit s
    let t := fun x => a x f-q x f
    let v := ∑ i, (a (s i) f+q (s i) f)
    have it : Integrable t μ := (ia f).sub (iq f)
    have isum : Integrable (fun g:Sample n X=> ∑ i,t (g i)) P :=
      integrable_finset_sum _ (fun i _=>((evalPreserving μ i).integrable_comp it.1).2 it)
    have eqn (g:Sample n X) : ghostProcess a q fit (g,s) = (∑ i,t (g i))-v := by
      simp only [ghostProcess, t, v, f, sum_sub_distrib]
    simp only [eqn, integral_sub isum (integrable_const v), integral_const,
      measureReal_univ_eq_one, one_smul]
    rw [integralTotals μ t it]
    unfold t
    rw [integral_sub (ia f) (iq f), aRisk]
    have pq := mul_le_mul_of_nonneg_left (population f) (Nat.cast_nonneg n : (0:ℝ)≤n)
    have eq := empirical s
    have qq : 0 ≤ ∑ i,q (s i) f := sum_nonneg (fun i _=>ipos (s i) f)
    change (∑ i,q (s i) f) ≤ -(∑ i,a (s i) f)/2 at eq
    simp only [v,sum_add_distrib]
    change (n:ℝ)*riskGap f ≤ _
    nlinarith
  rw [integral_prod_symm _ ig, ← integral_const_mul]
  exact integral_mono (ir.const_mul _) ig.integral_prod_right given

/-- Expected excess risk of bounded convex least squares, with the (as yet
unscaled) linear sign multiplier and negative squared-distance offset. -/
theorem offsetERM (μ : Measure X) [IsProbabilityMeasure μ] {n} (a q linear:X→Family F)
    (fit : Sample n X→F) (riskGap:F→ℝ)
    (ia:∀ f,Integrable (fun x=>a x f) μ) (iq:∀ f,Integrable (fun x=>q x f) μ)
    (ipos:∀ x f,0 ≤ q x f)
    (population:∀ f,(∫ x,q x f ∂μ) ≤ riskGap f)
    (aRisk:∀ f,(∫ x,a x f ∂μ) = 2*riskGap f)
    (empirical:∀ s,(∑ i,q (s i) (fit s)) ≤ -(∑ i,a (s i) (fit s))/2)
    (lip:∀ x f g, |a x f-a x g| ≤ |linear x f-linear x g|)
    (ig:Integrable (ghostProcess a q fit) ((iid n μ).prod (iid n μ)))
    (ir:Integrable (fun s=>riskGap (fit s)) (iid n μ))
    (iu:∀ e,Integrable (fun s:Sample n X=>signedSup (offset q s) (fun i=>a (s i)) e) (iid n μ))
    (iv:∀ e,Integrable (fun s:Sample n X=>signedSup (offset q s) (fun i=>linear (s i)) e) (iid n μ)) :
    (n:ℝ)*(∫ s,riskGap (fit s) ∂iid n μ) ≤
      2*∫ s,signAverage (offset q s) (List.ofFn (fun i=>linear (s i))) ∂iid n μ := by
  apply (expectedGhostLower μ a q fit riskGap ia iq ipos population aRisk empirical ig ir).trans
  apply (symmetrizeOffset μ a q fit ig iu).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have iner (v:X→Family F)
      (hi:∀ e,Integrable (fun s:Sample n X=>signedSup (offset q s) (fun i=>v (s i)) e) (iid n μ)) :
      Integrable (fun s:Sample n X=>signAverage (offset q s) (List.ofFn (fun i=>v (s i)))) (iid n μ) := by
    simpa only [signIntegral_eq_average] using signIntegrable (iid n μ) _ hi
  apply integral_mono (iner a iu) (iner linear iv)
  intro s
  let pairs := List.ofFn (fun i:Fin n=>(a (s i),linear (s i)))
  have h := offsetContraction (offset q s) pairs (by
    intro p hp
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hp
    subst p
    exact lip _)
  simpa [pairs,List.map_ofFn,Function.comp_def] using h

end
end GenericML.Learning
