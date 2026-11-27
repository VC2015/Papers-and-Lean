import AffineAvoidance
import NegligibleRadialHull

/-! Exceptional images may be curved. A countable cover by Lipschitz charts
of dimension at most `n-2` still leaves the complement path connected in
every open convex region. The omitted set may be any subset of that cover. -/
open Set MeasureTheory Module
open scoped NNReal
noncomputable section
namespace DRSelection.AffineAvoidance
open DRSelection.RadialAvoidance
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {ι : Type*} [Countable ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] {f : ∀ i, E i → F}
  {s : ∀ i, Set (E i)} {K : ι → ℝ≥0} {bad : Set F}

theorem covered_rays_null (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (lip : ∀ i, LipschitzOnWith (K i) (f i) (s i)) (dim : ∀ i, finrank ℝ (E i) + 1 < finrank ℝ F)
    (cover : bad ⊆ ⋃ i, f i '' s i) (a : F) : μ (radialHull a bad) = 0 := by
  have h : radialHull a bad ⊆ radialHull a (⋃ i, f i '' s i) := by
    rintro z ⟨w,hw,t,he⟩
    exact ⟨w,cover hw,t,he⟩
  rw [radialHull_iUnion] at h
  exact measure_mono_null h (measure_iUnion_null (fun i => radialHull_null μ a (lip i) (dim i)))

theorem covered_null (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (lip : ∀ i, LipschitzOnWith (K i) (f i) (s i)) (dim : ∀ i, finrank ℝ (E i) + 1 < finrank ℝ F)
    (cover : bad ⊆ ⋃ i, f i '' s i) : μ bad = 0 := by
  exact measure_mono_null (fun w hw => ⟨w,hw,1,by simp⟩ : bad ⊆ radialHull (0 : F) bad)
    (covered_rays_null μ lip dim cover 0)

/-- The finite-dimensional measure may be chosen once for all charts and
all endpoints. No closedness assumption on the exceptional image is needed. -/
theorem pathConnected_diff_lipschitz_images (μ : Measure F) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [μ.IsOpenPosMeasure] (lip : ∀ i, LipschitzOnWith (K i) (f i) (s i))
    (dim : ∀ i, finrank ℝ (E i) + 1 < finrank ℝ F) (cover : bad ⊆ ⋃ i, f i '' s i)
    {U : Set F} (op : IsOpen U) (cv : Convex ℝ U) (hne : U.Nonempty) :
    IsPathConnected (U \ bad) ∧ U ⊆ closure (U \ bad) := by
  have null := covered_null μ lip dim cover
  refine ⟨pathConnected_diff_of_null_shadows μ cv (op.measure_ne_zero μ hne) null
    (fun x hx => measure_mono_null (shadow_subset_rayUnion bad hx.2) (covered_rays_null μ lip dim cover x)),?_⟩
  have dense := interior_eq_empty_iff_dense_compl.mp (Measure.interior_eq_empty_of_null null)
  exact dense.open_subset_closure_inter op

end DRSelection.AffineAvoidance
