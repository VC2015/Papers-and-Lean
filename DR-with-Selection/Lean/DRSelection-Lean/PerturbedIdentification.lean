import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A small positive identity perturbation makes weakly positive tangent
forms strictly positive. Local inversion at the true parameter ensures that
uniqueness of the perturbed solutions passes to the unperturbed one. -/
open Set Filter
open scoped Topology
namespace DRSelection.Univalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem identify_from_positive_perturbations (K : Set E) (f : E → E) {x z : E}
    (hx : x ∈ interior K) (hz : z ∈ K) (A : E ≃L[ℝ] E)
    (df : HasStrictFDerivAt f (A : E →L[ℝ] E) x)
    (unique : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ interior K, ∀ w ∈ K,
      f w + t • w = f u + t • u → w = u)
    (eq : f z = f x) : z = x := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let T := ContinuousLinearMap.fst ℝ ℝ E
  let P := ContinuousLinearMap.snd ℝ ℝ E
  let D := T.prod ((A : E →L[ℝ] E).comp P + T.smulRight x)
  let G := fun q : ℝ × E => (q.1, f q.2 + q.1 • q.2)
  have ht : HasStrictFDerivAt Prod.fst T ((0:ℝ),x) := hasStrictFDerivAt_fst
  have hp : HasStrictFDerivAt Prod.snd P ((0:ℝ),x) := hasStrictFDerivAt_snd
  have sd : HasStrictFDerivAt G D (0,x) := by
    simpa only [zero_smul,zero_add] using ht.prodMk ((df.comp (0,x) hp).add (ht.smul hp))
  have inj : Function.Injective D := by
    rintro ⟨s,u⟩ ⟨t,v⟩ h
    have hst : s=t := congrArg Prod.fst h
    subst t
    have he : A u + (s • x) = A v + (s • x) := congrArg Prod.snd h
    exact Prod.ext rfl (A.injective (add_right_cancel he))
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have sg : HasStrictFDerivAt G (B : (ℝ × E) →L[ℝ] (ℝ × E)) (0,x) := sd
  let L := sg.localInverse G B (0,x)
  have target : Tendsto (fun t : ℝ => (t,f z + t • z)) (𝓝[>] 0) (𝓝 (G (0,x))) := by
    change Tendsto _ _ (𝓝 ((0:ℝ),f x + (0:ℝ) • x))
    simpa only [eq,zero_smul,add_zero] using
      (tendsto_id.prodMk_nhds (tendsto_const_nhds.add (tendsto_id.smul_const z)) :
        Tendsto (fun t : ℝ => (t,f z + t • z)) (𝓝 0) (𝓝 ((0:ℝ), f z + (0:ℝ) • z))).mono_left nhdsWithin_le_nhds
  have near : Tendsto (fun t : ℝ => (L (t,f z + t • z)).2) (𝓝[>] 0) (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp (sg.localInverse_tendsto.comp target)
  have inside : ∀ᶠ t : ℝ in 𝓝[>] 0, (L (t,f z + t • z)).2 ∈ interior K :=
    near.eventually (isOpen_interior.mem_nhds hx)
  have rec := target.eventually sg.eventually_right_inverse
  have const : ∀ᶠ t : ℝ in 𝓝[>] 0, z = (L (t,f z + t • z)).2 := by
    filter_upwards [inside,unique,rec] with t tin tu tr
    have fst : (L (t, f z+t • z)).1 = t := congrArg Prod.fst tr
    have snd : f (L (t,f z+t • z)).2 + (L (t,f z+t • z)).1 • (L (t,f z+t • z)).2 = f z + t • z :=
      congrArg Prod.snd tr
    exact tu _ tin z hz (by rwa [fst,eq_comm] at snd)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' const) near
end DRSelection.Univalence
