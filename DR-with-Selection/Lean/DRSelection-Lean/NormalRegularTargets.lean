import LipschitzAvoidance
import AffineImageShadows

/-! The nonlinear normal extension sends a closed exceptional source set into
a closed exceptional target set. The latter can curve, but has null radial
shadows as long as its source is covered by finitely many affine subspaces of
codimension at least two. Thus regular targets form a dense open set and
remain path connected in every open convex neighborhood. -/
open MeasureTheory Set Module
open DRSelection.RadialAvoidance DRSelection.AffineAvoidance
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {K : Set E} {ι : Type*} [Finite ι]

noncomputable def regularTargets (p : Projection K) (f : E → E) (bad : Set E) : Set E :=
  (extension p f '' bad)ᶜ

theorem normal_regular_targets (p : Projection K) (compact : IsCompact K) (conv : Convex ℝ K)
    (f : E → E) (smooth : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (A : ι → AffineSubspace ℝ E) (codim : ∀ i, finrank ℝ (A i).direction + 1 < finrank ℝ E)
    {bad : Set E} (closed : IsClosed bad) (covered : bad ⊆ ⋃ i, (A i : Set E)) :
    IsOpen (regularTargets p f bad) ∧ Dense (regularTargets p f bad) ∧
    IsPathConnected (regularTargets p f bad) ∧
    (∀ U : Set E, IsOpen U → Convex ℝ U → U.Nonempty →
      IsPathConnected (U ∩ regularTargets p f bad) ∧ U ⊆ closure (U ∩ regularTargets p f bad)) ∧
    (IsLocalHomeomorphOn (extension p f) badᶜ →
      IsLocalHomeomorphOn (extension p f) ((extension p f) ⁻¹' regularTargets p f bad)) := by
  classical
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := FiniteDimensional.proper_real E
  let μ : Measure E := μH[(finrank ℝ E : ℝ)]
  let g := extension p f
  have gc := extension_closed p compact f (fun x hx => (smooth x hx).continuousAt.continuousWithinAt)
  obtain ⟨C,lip⟩ := normal_map_lipschitz p compact conv smooth
  have rays (a : E) : μ (radialHull a (g '' bad)) = 0 := by
    have sub : radialHull a (g '' bad) ⊆ radialHull a (⋃ i, g '' (A i : Set E)) := by
      rintro z ⟨_,⟨w,hw,rfl⟩,t,he⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (covered hw)
      exact ⟨g w,mem_iUnion.mpr ⟨i,w,hi,rfl⟩,t,he⟩
    rw [radialHull_iUnion] at sub
    exact measure_mono_null sub (measure_iUnion_null (fun i =>
      radialHull_affine_null μ a (A i) lip (codim i)))
  have null : μ (g '' bad) = 0 := measure_mono_null
    (fun z hz => ⟨z,hz,1,by simp⟩ : g '' bad ⊆ radialHull (0:E) (g '' bad)) (rays 0)
  have dense : Dense (regularTargets p f bad) :=
    interior_eq_empty_iff_dense_compl.mp (Measure.interior_eq_empty_of_null null)
  have localPc (U : Set E) (o : IsOpen U) (c : Convex ℝ U) (n : U.Nonempty) :
      IsPathConnected (U ∩ regularTargets p f bad) :=
    pathConnected_diff_of_null_shadows μ c (o.measure_ne_zero μ n) null (fun x hx =>
      measure_mono_null (shadow_subset_rayUnion (g '' bad) hx.2) (rays x))
  exact ⟨(gc bad closed).isOpen_compl,dense, by
    simpa using localPc univ isOpen_univ convex_univ univ_nonempty,
    fun U o c n => ⟨localPc U o c n,dense.open_subset_closure_inter o⟩,
    fun charts => charts.mono (fun x hx hbad => hx ⟨x,hbad,rfl⟩)⟩

/-- In particular the exceptional source can be taken to be the entire
finite union, which is automatically closed. -/
theorem finite_seam_regular_targets (p : Projection K) (compact : IsCompact K) (conv : Convex ℝ K)
    (f : E → E) (smooth : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (A : ι → AffineSubspace ℝ E) (codim : ∀ i, finrank ℝ (A i).direction + 1 < finrank ℝ E) :
    let bad := ⋃ i, (A i : Set E)
    let C := regularTargets p f bad
    IsOpen C ∧ Dense C ∧ IsPathConnected C ∧
    (∀ U : Set E, IsOpen U → Convex ℝ U → U.Nonempty → IsPathConnected (U ∩ C) ∧ U ⊆ closure (U ∩ C)) ∧
    (IsLocalHomeomorphOn (extension p f) badᶜ → IsLocalHomeomorphOn (extension p f) ((extension p f) ⁻¹' C)) :=
  normal_regular_targets p compact conv f smooth A codim
    (isClosed_iUnion_of_finite fun i => (A i).closed_of_finiteDimensional) Subset.rfl

end DRSelection.PolytopeNormal
