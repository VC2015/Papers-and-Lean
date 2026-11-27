import GenericML.LearningSigns
namespace GenericML.Learning
open MeasureTheory Set Function Finset
noncomputable section

variable {X F : Type*} [MeasurableSpace X]
abbrev Sample (n:ℕ) (X:Type*) := Fin n→X
abbrev iid (n:ℕ) (μ:Measure X) := Measure.pi (fun _ : Fin n=>μ)

private def rowSwap (b:Bool) : (X×X) ≃ᵐ (X×X) :=
  if b then MeasurableEquiv.refl _ else MeasurableEquiv.prodComm

/-- Swap any subset of coordinates between two independent copies of the
sample. The same involution applies to arbitrary, including non-discrete, data laws. -/
def swapSamples {n} (e:Fin n→Bool) : (Sample n X × Sample n X) ≃ᵐ (Sample n X × Sample n X) :=
  let pack := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)
  pack.symm.trans ((MeasurableEquiv.piCongrRight (fun i=>rowSwap (X:=X) (e i))).trans pack)

theorem swapPreserving (μ:Measure X) [IsProbabilityMeasure μ] {n} (e:Fin n→Bool) :
    MeasurePreserving (swapSamples (X:=X) e) ((iid n μ).prod (iid n μ)) ((iid n μ).prod (iid n μ)) := by
  have unpack := measurePreserving_arrowProdEquivProdArrow X X (Fin n) (fun _=>μ) (fun _=>μ)
  have hs (i:Fin n) : MeasurePreserving (rowSwap (X:=X) (e i)) (μ.prod μ) (μ.prod μ) := by
    cases h : e i
    · simpa [rowSwap,h] using (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))
    · simpa [rowSwap,h] using (MeasurePreserving.id (μ.prod μ))
  exact unpack.comp ((measurePreserving_pi (fun _=>μ.prod μ) (fun _=>μ.prod μ) hs).comp unpack.symm)

private theorem rowValues {n} (e : Fin n→Bool) (z : Sample n X × Sample n X) (i:Fin n) :
    ((swapSamples e z).1 i,(swapSamples e z).2 i) =
      if e i then (z.1 i,z.2 i) else (z.2 i,z.1 i) := by
  change (rowSwap (e i)) (z.1 i,z.2 i) = _
  cases h : e i <;> rfl

def offset {n} (q : X→Family F) (s:Sample n X) : Family F :=
  -total (fun i=>q (s i))

/-- Empirical ghost excess evaluated at the fit on the second sample. -/
def ghostProcess {n} (a q : X→Family F) (fit:Sample n X→F) (z:Sample n X × Sample n X) : ℝ :=
  ∑ i, ((a (z.1 i) (fit z.2) - q (z.1 i) (fit z.2)) -
    (a (z.2 i) (fit z.2) + q (z.2 i) (fit z.2)))

theorem signedGhostBound {n} (a q : X→Family F) (fit:Sample n X→F)
    (e:Fin n→Bool) (z:Sample n X × Sample n X) :
    ghostProcess a q fit (swapSamples e z) ≤
      signedSup (offset q z.1) (fun i=>a (z.1 i)) e +
      signedSup (offset q z.2) (fun i=>a (z.2 i)) (flip e) := by
  let f := fit (swapSamples e z).2
  have point (i:Fin n) :
      (a ((swapSamples e z).1 i) f - q ((swapSamples e z).1 i) f) -
      (a ((swapSamples e z).2 i) f + q ((swapSamples e z).2 i) f) =
      (- q (z.1 i) f + signValue (e i)*a (z.1 i) f) +
        (- q (z.2 i) f + signValue (flip e i)*a (z.2 i) f) := by
    have h := rowValues e z i
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    cases v:e i <;> simp [v,flip,signValue] at h1 h2 ⊢ <;> rw [h1,h2] <;> ring
  have up (s:Sample n X) (mask:Fin n→Bool) :
      (∑ i, (-q (s i) f+signValue (mask i)*a (s i) f)) ≤
      signedSup (offset q s) (fun i=>a (s i)) mask := by
    simpa only [offset, Family.add_apply, Family.neg_apply, total_apply, Family.smul_apply,
      sum_add_distrib,sum_neg_distrib] using
        ((offset q s)+total (fun i=>signValue (mask i) • a (s i))).le_sup f
  unfold ghostProcess
  change (∑ i, ((a ((swapSamples e z).1 i) f-q ((swapSamples e z).1 i) f)-(a ((swapSamples e z).2 i) f+q ((swapSamples e z).2 i) f))) ≤ _
  simp only [point,sum_add_distrib]
  simpa only [sum_add_distrib] using add_le_add (up z.1 e) (up z.2 (flip e))

/-- In-expectation symmetrization with the negative quadratic offset retained.
Integrability concerns only the data-dependent fit and the indicated suprema. -/
theorem symmetrizeOffset (μ : Measure X) [IsProbabilityMeasure μ] {n}
    (a q : X→Family F) (fit:Sample n X→F)
    (ig : Integrable (ghostProcess a q fit) ((iid n μ).prod (iid n μ)))
    (iu : ∀ e, Integrable (fun s:Sample n X=>signedSup (offset q s) (fun i=>a (s i)) e) (iid n μ)) :
    (∫ z,ghostProcess a q fit z ∂(iid n μ).prod (iid n μ)) ≤
      2 * ∫ s, signAverage (offset q s) (List.ofFn (fun i=>a (s i))) ∂iid n μ := by
  let P := iid n μ
  let U := fun (e:Fin n→Bool) (s:Sample n X)=>signedSup (offset q s) (fun i=>a (s i)) e
  let G := ghostProcess a q fit
  have one (e : Fin n→Bool) : (∫ z, G z ∂P.prod P) ≤ (∫ s,U e s ∂P)+(∫ s,U (flip e) s ∂P) := by
    have hp := swapPreserving μ e
    have hi : Integrable (fun z=>G (swapSamples e z)) (P.prod P) := (hp.integrable_comp ig.aestronglyMeasurable).2 ig
    have hf : MeasurePreserving Prod.fst (P.prod P) P := ⟨measurable_fst, by simp [P]⟩
    have hs : MeasurePreserving Prod.snd (P.prod P) P := ⟨measurable_snd, by simp [P]⟩
    have left : Integrable (fun z:Sample n X×Sample n X=>U e z.1) (P.prod P) := (hf.integrable_comp (iu e).1).2 (iu e)
    have right : Integrable (fun z:Sample n X×Sample n X=>U (flip e) z.2) (P.prod P) := (hs.integrable_comp (iu (flip e)).1).2 (iu (flip e))
    have h := integral_mono hi (left.add right) (signedGhostBound a q fit e)
    simp only [Pi.add_apply] at h
    rw [hp.integral_comp' G, integral_add left right, integral_fun_fst, integral_fun_snd] at h
    simpa [U,P] using h
  have h := signIntegral_mono _ _ one
  rw [signIntegral_const, signIntegral_add, signIntegral_flip (fun e=>∫ s,U e s ∂P)] at h
  have comm := signFubini P U iu
  simp only [U,signIntegral_eq_average] at comm
  change (∫ z,G z ∂P.prod P) ≤ 2*(∫ s,signAverage (offset q s) _ ∂P)
  rw [comm]
  linarith

end
end GenericML.Learning
