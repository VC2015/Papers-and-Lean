import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Varying an intermediate point freely avoids an exceptional set of
codimension at least two. For a Lipschitz image of a k-dimensional set,
every line through the endpoint and the exceptional image can be
parametrized by k coordinates and one real scale. The resulting ruled
set has Hausdorff dimension at most k+1. -/
open MeasureTheory Set
open scoped Pointwise ENNReal NNReal
noncomputable section
namespace DRSelection.RadialAvoidance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The union of whole lines from a fixed endpoint through the set.
Allowing negative scales only enlarges the exceptional set. -/
noncomputable def radialHull (a : F) (s : Set F) : Set F := {z | ∃ w ∈ s, ∃ t : ℝ, z = a + t • (w-a)}

theorem radialHull_dimH (a : F) {f : E → F} {s : Set E} {K : ℝ≥0}
    (lip : LipschitzOnWith K f s) :
    dimH (radialHull a (f '' s)) ≤ (Module.finrank ℝ E : ℝ≥0∞) + 1 := by
  let D := s ×ˢ (univ : Set ℝ)
  let lift := fun z : E × ℝ => (f z.1,z.2)
  have lip₁ : LipschitzOnWith (K*1) (fun z : E × ℝ => f z.1) D :=
    lip.comp LipschitzWith.prod_fst.lipschitzOnWith (fun _ hz => hz.1)
  have hl := lip₁.prodMk (LipschitzWith.prod_snd.lipschitzOnWith (s:=D))
  let ray := fun z : F × ℝ => a + z.2 • (z.1-a)
  have smooth : ContDiff ℝ 1 ray := contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have sub : radialHull a (f '' s) ⊆ ray '' (lift '' D) := by
    rintro z ⟨_,⟨x,hx,rfl⟩,t,rfl⟩
    exact ⟨(f x,t),⟨(x,t),⟨hx,mem_univ _⟩,rfl⟩,rfl⟩
  calc
    dimH (radialHull a (f '' s)) ≤ dimH (ray '' (lift '' D)) := dimH_mono sub
    _ ≤ dimH (lift '' D) := smooth.contDiffOn.dimH_image_le convex_univ (subset_univ _)
    _ ≤ dimH D := hl.dimH_image_le
    _ ≤ dimH (univ : Set (E × ℝ)) := dimH_mono (subset_univ _)
    _ = _ := by rw [Real.dimH_univ_eq_finrank,Module.finrank_prod,Module.finrank_self]; simp

/-- The image may be unbounded. Only its Lipschitz parametrization and
the dimension difference enter the Haar-null conclusion. -/
theorem radialHull_null [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [SigmaFinite μ] [μ.IsAddLeftInvariant] (a : F) {f : E → F} {s : Set E} {K : ℝ≥0}
    (lip : LipschitzOnWith K f s) (codim : Module.finrank ℝ E + 1 < Module.finrank ℝ F) :
    μ (radialHull a (f '' s)) = 0 := by
  letI := FiniteDimensional.proper_real F
  let d : ℝ≥0 := Module.finrank ℝ F
  have ac : μ ≪ μH[(d:ℝ)] := by
    dsimp [d]
    simpa only [NNReal.coe_natCast] using
      (Measure.absolutelyContinuous_isAddHaarMeasure μ (μH[(Module.finrank ℝ F : ℝ)] : Measure F))
  apply measure_zero_of_dimH_lt ac
  apply (radialHull_dimH a lip).trans_lt
  simpa [d,ENNReal.coe_natCast] using
    (show (Module.finrank ℝ E : ℝ≥0∞) + 1 < (Module.finrank ℝ F : ℝ≥0∞) by exact_mod_cast codim)

theorem dense_compl_radialHull (a : F) {f : E → F} {s : Set E} {K : ℝ≥0}
    (lip : LipschitzOnWith K f s) (codim : Module.finrank ℝ E + 1 < Module.finrank ℝ F) :
    Dense (radialHull a (f '' s))ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  exact (radialHull_dimH a lip).trans_lt (by exact_mod_cast codim)

omit [FiniteDimensional ℝ F] in
/-- Countably many charts can be combined without any common Lipschitz
constant or bound on their images. -/
theorem radialHull_iUnion {ι : Type*} (a : F) (s : ι → Set F) :
    radialHull a (⋃ i, s i) = ⋃ i, radialHull a (s i) := by
  ext z
  constructor
  · rintro ⟨w,hw,t,e⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨i,w,hi,t,e⟩
  · intro hz
    obtain ⟨i,w,hw,t,e⟩ := mem_iUnion.mp hz
    exact ⟨w,mem_iUnion.mpr ⟨i,hw⟩,t,e⟩

end DRSelection.RadialAvoidance
