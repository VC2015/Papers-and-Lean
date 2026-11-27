import ProperLocalUnivalence
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

open Filter Set Function Topology Asymptotics
open scoped NNReal
namespace DRSelection.Univalence

variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A remainder whose two-point Lipschitz constant tends to zero stays
strictly flat after a Lipschitz change of its argument. -/
theorem strict_zero_after_lipschitz (r : H → V) (g : E → H) (x : E) {k : ℝ≥0}
    (flat : HasStrictFDerivAt r (0 : H →L[ℝ] V) (g x)) (lip : LipschitzWith k g) :
    HasStrictFDerivAt (r ∘ g) (0 : E →L[ℝ] V) x := by
  have small : (fun p : H × H => r p.1 - r p.2) =o[𝓝 (g x,g x)] fun p : H × H => p.1-p.2 := by
    simpa using flat.isLittleO
  have cont : Tendsto (fun p : E × E => (g p.1,g p.2)) (𝓝 (x,x)) (𝓝 (g x,g x)) :=
    ((lip.continuous.comp continuous_fst).prodMk (lip.continuous.comp continuous_snd)).continuousAt
  have big : (fun p : E × E => g p.1-g p.2) =O[𝓝 (x,x)] fun p : E × E => p.1-p.2 :=
    .of_bound (k:ℝ) <| .of_forall fun p => by simpa [dist_eq_norm] using lip.dist_le_mul p.1 p.2
  apply HasStrictFDerivAt.of_isLittleO
  simpa only [Function.comp_apply,ContinuousLinearMap.zero_apply,sub_zero] using
    (small.comp_tendsto cont).trans_isBigO big

variable [CompleteSpace E]

/-- Near a point of a polyhedral normal manifold, the projection is
piecewise affine. If its linearized normal map has a Lipschitz inverse,
conjugating the nonlinear normal map by this inverse gives strict derivative
the identity. The chart is the ordinary inverse-function chart in these
coordinates. The projection itself may have a corner at the point. -/
theorem normal_map_chart (f P : E → E) {k : ℝ≥0} (hP : LipschitzWith k P)
    (x : E) (J : E →L[ℝ] E) (df : HasStrictFDerivAt f J (P x))
    (L : E ≃ₜ E) {k' : ℝ≥0} (hinv : LipschitzWith k' L.symm) (c : E)
    (linearized : ∀ᶠ z in 𝓝 x, L z = J (P z) + (z-P z) + c) :
    ∃ e : PartialHomeomorph E E, x ∈ e.source ∧ (fun z => f (P z) + (z-P z)) = e := by
  let N : E → E := fun z => f (P z) + (z-P z)
  let r : E → E := fun z => f z - J z
  have dr : HasStrictFDerivAt r (0 : E →L[ℝ] E) (P x) := by
    simpa [r] using df.sub (J.hasStrictFDerivAt (x:=P x))
  let g := P ∘ L.symm
  have flat : HasStrictFDerivAt (r ∘ g) (0 : E →L[ℝ] E) (L x) :=
    strict_zero_after_lipschitz r g (L x) (by simpa [g] using dr) (hP.comp hinv)
  have df' : HasStrictFDerivAt (fun y => y + (r ∘ g) y - c)
      (ContinuousLinearMap.id ℝ E) (L x) := by
    simpa using ((hasStrictFDerivAt_id (𝕜:=ℝ) (L x)).add flat).sub_const c
  have nc : HasStrictFDerivAt (N ∘ L.symm) (ContinuousLinearMap.id ℝ E) (L x) := by
    apply df'.congr_of_eventuallyEq
    have hi : Tendsto L.symm (𝓝 (L x)) (𝓝 x) := by simpa using (L.symm.continuous.continuousAt (x:=L x)).tendsto
    filter_upwards [hi.eventually linearized] with y hy
    simp only [L.apply_symm_apply] at hy
    change y + (f (P (L.symm y))-J (P (L.symm y))) - c = f (P (L.symm y)) + (L.symm y - P (L.symm y))
    conv_lhs => congr; congr; rw [hy]
    abel
  let e := (show HasStrictFDerivAt (N ∘ L.symm) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) (L x) from nc).toPartialHomeomorph _
  have he : L x ∈ e.source :=
    (show HasStrictFDerivAt (N ∘ L.symm) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) (L x) from nc).mem_toPartialHomeomorph_source
  refine ⟨L.toPartialHomeomorph.trans e,⟨trivial,he⟩,?_⟩
  funext z
  change N z = N (L.symm (L z))
  rw [L.symm_apply_apply]

end DRSelection.Univalence
