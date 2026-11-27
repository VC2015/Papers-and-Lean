import CovariateLift
import HadamardDelta

/-! A functional of coefficient curves and scalar covariate moments
acts on their natural product space. Evaluating the moment slots of the
joint path at one fixed time recovers this representation. -/
open Filter Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.TwoStep DRSelection.HadamardDelta
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta

/-- Precomposing by a continuous linear map transports the domain and maps
admissible tangent directions through the same linear map. -/
theorem tangential_precomp_linear {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} {D T : Set G}
    {U : Set E} {x : E} (A : E →L[ℝ] G) {L : G →L[ℝ] F}
    (deriv : HasTangentialDeriv f D T (A x) L) (tangent : MapsTo A U T) :
    HasTangentialDeriv (f ∘ A) (A ⁻¹' D) U x (L.comp A) := by
  refine ⟨deriv.1,?_⟩
  intro t v u hu ht pos hv dom
  have valid : ∀ᶠ n in atTop, A x+t n • A (v n) ∈ D := by
    filter_upwards [dom] with n hn
    simpa only [mem_preimage,map_add,map_smul] using hn
  have h := deriv.2 t (fun n => A (v n)) (A u) (tangent hu) ht pos
    (A.continuous.continuousAt.tendsto.comp hv) valid
  simpa only [change,Function.comp_apply,map_add,map_smul,ContinuousLinearMap.comp_apply] using h

/-- The increment of a functional extended to joint paths is the original
increment evaluated on the extracted parameters, including at moving bases. -/
theorem change_precomp_linear {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : G → F) (A : E →L[ℝ] G) (x : E) (t : ℝ) (v : E) :
    change (f ∘ A) x t v = change f (A x) t (A v) := by
  simp [change]

end DRSelection.HadamardDelta
namespace DRSelection.ScoreCovariates

/-- Read every coefficient path unchanged and every scalar moment at one
fixed time. The choice of time has no effect on constant moment paths. -/
noncomputable def extractMoments (q k : ℕ) (t : Time) :
    (Fin (q+k) → Path) →L[ℝ] ((Fin q → Path) × (Fin k → ℝ)) :=
  firstBlock.prod (ContinuousLinearMap.pi fun j =>
    (BoundedContinuousFunction.evalCLM ℝ t).comp (ContinuousLinearMap.proj (Fin.natAdd q j)))

theorem extractMoments_apply {q k : ℕ} (t : Time) (z : Fin (q+k) → Path) :
    extractMoments q k t z = (fun i => z (i.castAdd k), fun j => z (Fin.natAdd q j) t) := rfl

theorem extractMoments_append {q k : ℕ} (t : Time) (b : Fin q → Path) (m : Fin k → ℝ) :
    extractMoments q k t (Fin.append b (fun j => BoundedContinuousFunction.const Time (m j))) = (b,m) := by
  rw [extractMoments_apply]
  simp

/-- Every continuous vector of paths gives continuous coefficient
directions and an unrestricted finite-dimensional moment direction. -/
theorem extractMoments_tangents (q k : ℕ) (t : Time) :
    MapsTo (extractMoments q k t) (range (vectorEmbed (q+k)))
      ((range (vectorEmbed q)) ×ˢ (univ : Set (Fin k → ℝ))) := by
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨fun i => z (i.castAdd k),rfl⟩,mem_univ _⟩

/-- A derivative on continuous coefficient directions and Euclidean
moment directions supplies the derivative needed by the joint path
delta theorem. Its application simply reads the scalar moment increments. -/
theorem finite_moment_tangential_deriv {q k : ℕ} (t : Time)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ((Fin q → Path) × (Fin k → ℝ)) → F}
    {D : Set ((Fin q → Path) × (Fin k → ℝ))} {x : Fin (q+k) → Path}
    {L : ((Fin q → Path) × (Fin k → ℝ)) →L[ℝ] F}
    (deriv : HasTangentialDeriv f D ((range (vectorEmbed q)) ×ˢ (univ : Set (Fin k → ℝ)))
      (extractMoments q k t x) L) :
    HasTangentialDeriv (f ∘ extractMoments q k t) ((extractMoments q k t) ⁻¹' D)
      (range (vectorEmbed (q+k))) x (L.comp (extractMoments q k t)) :=
  tangential_precomp_linear _ deriv (extractMoments_tangents q k t)

end DRSelection.ScoreCovariates
