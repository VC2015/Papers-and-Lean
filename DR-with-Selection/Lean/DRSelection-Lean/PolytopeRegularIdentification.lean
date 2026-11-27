import PolytopeNormalMap
import RegularTargetIdentification

/-! Singular normal cells may map to a curved exceptional set. If their
complement is connected and dense, the number of inverse images there is
one. This identifies any interior parameter against all competitors. -/
open Set Filter Metric Function
open scoped Topology InnerProductSpace
namespace DRSelection.PolytopeNormal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem regular_remote_fiber (V : Set E) (fin : V.Finite) (ne : V.Nonempty)
    (p : Projection (convexHull ℝ V)) (f : E → E) (hf : ContinuousOn f (convexHull ℝ V))
    (C : Set E) (denseC : Dense C) : ∃ y ∈ C, ∃! x, extension p f x = y := by
  have hk := fin.isCompact_convexHull
  obtain ⟨B,_,bound⟩ := (hk.image_of_continuousOn (continuousOn_id.sub hf)).isBounded.exists_pos_norm_le
  have bnd (u : E) (hu : u ∈ convexHull ℝ V) : ‖u-f u‖ ≤ B := bound _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,t,normals⟩ := vertex_neighborhood V fin ne (1+B)
  have vK := subset_convexHull ℝ V hv
  let center := v + t • v
  obtain ⟨y,hy,hyC⟩ := denseC.inter_open_nonempty _ (isOpen_ball (x:=center) (ε:=1))
    ⟨center,mem_ball_self zero_lt_one⟩
  have proj (z : E) (hz : ‖z‖ ≤ B) : p.proj (y+z) = v := by
    apply p.eq_of_normal vK
    have norm : ‖(y-center)+z‖ ≤ 1+B :=
      (norm_add_le _ _).trans (add_le_add (by simpa only [mem_ball, dist_eq_norm] using (mem_ball.mp hy).le) hz)
    have eq : y+z-v = t • v + ((y-center)+z) := by dsimp [center]; abel
    rw [eq]
    exact normals _ norm
  refine ⟨y,hyC,y+(v-f v),?_,?_⟩
  · change f (p.proj _) + (_ - p.proj _) = y
    rw [proj _ (bnd v vK)]; abel
  intro x hx
  have e : x = y + (p.proj x - f (p.proj x)) := by rw [←hx]; unfold extension; abel
  have pv := congrArg p.proj e
  rw [proj _ (bnd _ (p.mem _))] at pv
  rwa [pv] at e

/-- A connected dense open set of regular target values identifies the
parameter at every interior point of a full-dimensional compact polytope. -/
theorem identifies_interior_of_regular_targets (V : Set E) (fin : V.Finite)
    (p : Projection (convexHull ℝ V)) (f : E → E) (hf : ContinuousOn f (convexHull ℝ V))
    (C : Set E) (oc : IsOpen C) (cc : IsPreconnected C) (denseC : Dense C)
    (reg : IsLocalHomeomorphOn (extension p f) ((extension p f) ⁻¹' C))
    (openInt : ∀ z ∈ interior (convexHull ℝ V), (𝓝 z).map f = 𝓝 (f z))
    {x z : E} (hx : x ∈ interior (convexHull ℝ V)) (hz : z ∈ convexHull ℝ V)
    (eq : f z = f x) : z = x := by
  let K := convexHull ℝ V
  let g := extension p f
  have ne : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,convexHull_empty] at hz
    exact hz
  have cont : Continuous g := by
    have cf : Continuous (fun w => f (p.proj w)) :=
      continuous_iff_continuousOn_univ.mpr (hf.comp p.lipschitz.continuous.continuousOn (fun w _ => p.mem w))
    exact cf.add (continuous_id.sub p.lipschitz.continuous)
  have inj := DRSelection.Univalence.injOn_regular_preimage g C oc cc cont
    (extension_closed p fin.isCompact_convexHull f hf) reg (regular_remote_fiber V fin ne p f hf C denseC)
  have near (u : E) (hu : u ∈ interior K) : (𝓝 u).map g = 𝓝 (g u) := by
    have ge : g =ᶠ[𝓝 u] f := Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hu) (fun w hw => extension_eq _ _ hw)
    rw [Filter.map_congr ge,ge.self_of_nhds]
    exact openInt u hu
  apply DRSelection.Univalence.unique_against_closure g cont C denseC inj (interior K) near hx
  · have closureEq := (convex_convexHull ℝ V).closure_interior_eq_closure_of_nonempty_interior
       (show (interior K).Nonempty from ⟨x,hx⟩)
    change z ∈ closure (interior (convexHull ℝ V))
    rw [closureEq]
    exact subset_closure hz
  · change extension p f z = extension p f x
    rwa [extension_eq p f hz,extension_eq p f (interior_subset hx)]

end DRSelection.PolytopeNormal
