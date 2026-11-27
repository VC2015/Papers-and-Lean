import NegligibleRadialHull
import PolytopeNormalMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact convex parameter set gives a single bound for the moment
derivative. Consequently its normal extension is Lipschitz on the
whole space, including points at which the nearest-face projection is
nonsmooth. Exceptional affine strata of codimension at least two can
therefore be discarded when selecting an intermediate point. -/
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace DRSelection.RadialAvoidance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem lipschitz_on_compact_convex {S : Set E} (compact : IsCompact S) (conv : Convex ℝ S)
    (ne : S.Nonempty) {f : E → E} (sm : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ≥0, LipschitzOnWith C f S := by
  have cont : ContinuousOn (fun x => ‖fderiv ℝ f x‖₊) S := by
    intro x hx
    exact ((sm x hx).fderiv_right (m:=0) (by norm_num)).continuousAt.nnnorm.continuousWithinAt
  obtain ⟨a,ha,top⟩ := compact.exists_isMaxOn ne cont
  exact ⟨_,Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx => (sm x hx).differentiableAt (by norm_num)) (fun x hx => top hx) conv⟩

omit [FiniteDimensional ℝ E] in
theorem normal_map_lipschitz {S : Set E} (P : PolytopeNormal.Projection S) (compact : IsCompact S)
    (conv : Convex ℝ S) {f : E → E} (sm : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ≥0, LipschitzWith C (PolytopeNormal.extension P f) := by
  obtain ⟨C,lc⟩ := lipschitz_on_compact_convex compact conv ⟨_,P.mem 0⟩ sm
  have pg : LipschitzWith C (fun x => f (P.proj x)) := by
    intro x y
    exact (lc (P.mem x) (P.mem y)).trans (mul_le_mul_left' (by simpa using P.lipschitz x y) _)
  exact ⟨_,pg.add (LipschitzWith.id.sub P.lipschitz)⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The radial shadow of the image of an affine set is null whenever its
affine dimension is at most the ambient dimension minus two. -/
theorem radialHull_affine_null (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (a : E) (A : AffineSubspace ℝ E) {g : E → E} {C : ℝ≥0} (lip : LipschitzWith C g)
    (codim : Module.finrank ℝ A.direction + 1 < Module.finrank ℝ E) :
    μ (radialHull a (g '' (A : Set E))) = 0 := by
  classical
  rcases (A : Set E).eq_empty_or_nonempty with empty|⟨o,ho⟩
  · simp [empty,radialHull]
  let chart := fun z : A.direction => (z:E)+o
  have chartIso : Isometry chart := by
    intro x y
    change edist ((x:E)+o) ((y:E)+o) = edist (x:E) (y:E)
    exact edist_add_right _ _ _
  have image : g '' (A : Set E) = (g ∘ chart) '' univ := by
    ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      refine ⟨⟨b-o, A.vsub_mem_direction hb ho⟩,mem_univ _,?_⟩
      simp [chart]
    · rintro ⟨z,_,rfl⟩
      exact ⟨chart z,A.vadd_mem_of_mem_direction z.property ho,rfl⟩
  rw [image]
  exact radialHull_null μ a (lip.comp chartIso.lipschitz).lipschitzOnWith codim

end DRSelection.RadialAvoidance
