import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! The Jacobian in the parameter direction determines whether a small change
in the score can be attained while the threshold is held fixed. Adjoining the
threshold as the first component makes the joint derivative square. Its local
inverse gives both the nearby levels and the derivative of the identified root. -/

open Set Filter
open scoped Topology
noncomputable section

namespace DRSelection.ImplicitRoot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative of the map taking a threshold and parameter to the
same threshold and its population score. -/
noncomputable def augmented (D : (ℝ × E) →L[ℝ] E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod D

private theorem invertible_of_injective {A : E →L[ℝ] E}
    (h : Function.Injective A) : A.IsInvertible := by
  let f := A.toLinearMap
  have hi : Function.Injective f := h
  let e := (LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

private theorem augmented_invertible (D : (ℝ × E) →L[ℝ] E)
    {c : ℝ} (hc : 0 < c) (lower : ∀ h : E, c * ‖h‖ ≤ ‖D (0,h)‖) :
    (augmented D).IsInvertible := by
  apply invertible_of_injective
  rintro ⟨s,x⟩ ⟨t,y⟩ he
  have ht : s = t := congrArg Prod.fst he
  subst t
  have hz : D (s,x) = D (s,y) := congrArg Prod.snd he
  have hzero : D (0,x-y) = 0 := by
    have hh : (0,x-y) = (s,x) - (s,y) := by simp
    rw [hh,map_sub,hz,sub_self]
  have h := lower (x-y)
  rw [hzero,norm_zero] at h
  have eq : x-y = 0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _))
  rw [sub_eq_zero.mp eq]

/-- A change of the target and threshold close to a true zero can be
matched by a parameter in the admissible set. -/
theorem nearby_levels_attained (F : ℝ × E → E) (J : ℝ × E → (ℝ × E) →L[ℝ] E)
    {K : Set E} {t : ℝ} {x : E} (inside : x ∈ interior K)
    (zero : F (t,x) = 0)
    (der : ∀ᶠ p in 𝓝 (t,x), HasFDerivAt F (J p) p) (continuity : ContinuousAt J (t,x))
    {c : ℝ} (hc : 0 < c) (lower : ∀ v : E, c * ‖v‖ ≤ ‖J (t,x) (0,v)‖) :
    ∀ᶠ p : ℝ × E in 𝓝 (t,0), ∃ u ∈ K, F (p.1,u) = p.2 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := augmented_invertible (J (t,x)) hc lower
  let G := fun p : ℝ × E => (p.1,F p)
  have strict : HasStrictFDerivAt G (e : (ℝ × E) →L[ℝ] (ℝ × E)) (t,x) := by
    rw [he]
    exact hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt der continuity)
  have root : G (t,x) = (t,0) := Prod.ext rfl zero
  have near : {p : ℝ × E | p.2 ∈ K} ∈ 𝓝 (t,x) :=
    continuous_snd.continuousAt (mem_interior_iff_mem_nhds.mp inside)
  have rangeNear : ∀ᶠ p in 𝓝 (G (t,x)), ∃ u ∈ K, F (p.1,u) = p.2 := by
    filter_upwards [strict.localInverse_tendsto.eventually near,strict.eventually_right_inverse] with p hp eq
    let q := strict.localInverse G e (t,x) p
    exact ⟨q.2,hp,by rw [← eq]⟩
  rwa [root] at rangeNear

/-- The change in the parameter that offsets the change in the threshold,
written as the negative inverse parameter Jacobian times the threshold derivative. -/
noncomputable def rootDerivative (D : (ℝ × E) →L[ℝ] E) : ℝ →L[ℝ] E :=
  -((D.comp (ContinuousLinearMap.inr ℝ ℝ E)).inverse.comp
       (D.comp (ContinuousLinearMap.inl ℝ ℝ E)))

private theorem parameter_invertible (D : (ℝ × E) →L[ℝ] E)
    {c : ℝ} (hc : 0 < c) (lower : ∀ h : E, c * ‖h‖ ≤ ‖D (0,h)‖) :
    (D.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible := by
  apply invertible_of_injective
  intro x y hxy
  change D (0,x) = D (0,y) at hxy
  have hz : D (0,x-y) = 0 := by
    have eq : ((0:ℝ),x-y) = (0,x) - (0,y) := by simp
    rw [eq,map_sub,hxy,sub_self]
  have h := lower (x-y)
  rw [hz,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _)))

omit [FiniteDimensional ℝ E] in
private theorem derivative_block (D : (ℝ × E) →L[ℝ] E)
    (e : (ℝ × E) ≃L[ℝ] (ℝ × E)) (he : (e : (ℝ × E) →L[ℝ] (ℝ × E)) = augmented D)
    (invertible : (D.comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible) :
    (ContinuousLinearMap.snd ℝ ℝ E).comp
      ((e.symm : (ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inl ℝ ℝ E)) = rootDerivative D := by
  apply ContinuousLinearMap.ext
  intro u
  let p := e.symm (u,0)
  have full : augmented D p = (u,0) := by rw [← he]; exact e.apply_symm_apply _
  have first : p.1 = u := congrArg Prod.fst full
  have second : D p = 0 := congrArg Prod.snd full
  have split : (u, (0:E)) + (0,p.2) = p := by ext <;> simp [first]
  have cancel : D (u,0) + D (0,p.2) = 0 := by rw [← map_add,split,second]
  change p.2 = -(D.comp (ContinuousLinearMap.inr ℝ ℝ E)).inverse (D (u,0))
  rw [← map_neg,eq_comm,invertible.inverse_apply_eq]
  change - D (u,0) = D (0,p.2)
  exact (eq_neg_of_add_eq_zero_right (by simpa only [add_comm] using cancel)).symm

/-- Differentiating the continuous identified curve within its threshold set
also supplies the appropriate one-sided derivatives at interval endpoints. -/
theorem root_hasFDerivWithinAt (F : ℝ × E → E) (J : ℝ × E → (ℝ × E) →L[ℝ] E)
    {T : Set ℝ} (θ : ℝ → E) {t : ℝ} (ht : t ∈ T) (curve : ContinuousWithinAt θ T t)
    (zero : ∀ s ∈ T, F (s,θ s) = 0)
    (der : ∀ᶠ p in 𝓝 (t,θ t), HasFDerivAt F (J p) p) (continuity : ContinuousAt J (t,θ t))
    {c : ℝ} (hc : 0 < c) (lower : ∀ v : E, c * ‖v‖ ≤ ‖J (t,θ t) (0,v)‖) :
    HasFDerivWithinAt θ (rootDerivative (J (t,θ t))) T t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e,he⟩ := augmented_invertible (J (t,θ t)) hc lower
  let G := fun p : ℝ × E => (p.1,F p)
  have strict : HasStrictFDerivAt G (e : (ℝ × E) →L[ℝ] (ℝ × E)) (t,θ t) := by
    rw [he]
    exact hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt der continuity)
  let L := strict.localInverse G e (t,θ t)
  have rt : G (t,θ t) = (t,0) := Prod.ext rfl (zero t ht)
  have invDer : HasFDerivAt L (e.symm : (ℝ × E) →L[ℝ] (ℝ × E)) (t,0) :=
    rt ▸ strict.to_localInverse.hasFDerivAt
  have graph : Tendsto (fun s => (s,θ s)) (𝓝[T] t) (𝓝 (t,θ t)) :=
    continuousWithinAt_id.prodMk curve
  have agree : θ =ᶠ[𝓝[T] t] (fun s => (L (s,0)).2) := by
    filter_upwards [graph.eventually strict.eventually_left_inverse,self_mem_nhdsWithin] with s hs hT
    change L (s,F (s,θ s)) = (s,θ s) at hs
    rw [zero s hT] at hs
    exact (congrArg Prod.snd hs).symm
  have result := (invDer.comp t (ContinuousLinearMap.inl ℝ ℝ E).hasFDerivAt).snd.hasFDerivWithinAt (s := T)
  exact (result.congr_of_eventuallyEq agree (agree.self_of_nhdsWithin ht)).congr_fderiv
    (derivative_block _ e he (parameter_invertible _ hc lower))

/-- The root derivative varies continuously with the joint Jacobian along the
root curve. The hypotheses only require continuity of that Jacobian at graph
points and its existence in their neighborhoods. -/
theorem contDiffOn_root (F : ℝ × E → E) (J : ℝ × E → (ℝ × E) →L[ℝ] E)
    {T : Set ℝ} (θ : ℝ → E) (curve : ContinuousOn θ T)
    (zero : ∀ t ∈ T, F (t,θ t) = 0)
    (der : ∀ t ∈ T, ∀ᶠ p in 𝓝 (t,θ t), HasFDerivAt F (J p) p)
    (continuity : ∀ t ∈ T, ContinuousAt J (t,θ t))
    {c : ℝ} (hc : 0 < c) (lower : ∀ t ∈ T, ∀ v : E, c * ‖v‖ ≤ ‖J (t,θ t) (0,v)‖) :
    ContDiffOn ℝ 1 θ T := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have jac : ContinuousOn (fun t => J (t,θ t)) T := fun t ht =>
    (continuity t ht).comp_continuousWithinAt (f := fun s => (s,θ s)) (continuousWithinAt_id.prodMk (curve t ht))
  have param := jac.clm_comp (f := fun _ => ContinuousLinearMap.inr ℝ ℝ E) continuousOn_const
  have time := jac.clm_comp (f := fun _ => ContinuousLinearMap.inl ℝ ℝ E) continuousOn_const
  have inv : ContinuousOn (fun t => ((J (t,θ t)).comp (ContinuousLinearMap.inr ℝ ℝ E)).inverse) T := by
    intro t ht
    exact ((parameter_invertible _ hc (lower t ht)).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt (f := fun s => (J (s,θ s)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (param t ht)
  have derivContinuous : ContinuousOn (fun t => rootDerivative (J (t,θ t))) T := (inv.clm_comp time).neg
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2
  intro t ht
  refine ⟨T, by simpa [insert_eq_of_mem ht] using (self_mem_nhdsWithin : T ∈ 𝓝[T] t),
    by simp, fun s => rootDerivative (J (s,θ s)), ?_, contDiffOn_zero.mpr derivContinuous⟩
  intro s hs
  exact root_hasFDerivWithinAt F J θ hs (curve s hs) zero (der s hs) (continuity s hs) hc (lower s hs)

end DRSelection.ImplicitRoot
