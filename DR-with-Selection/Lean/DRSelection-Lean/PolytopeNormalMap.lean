import ProperLocalUnivalence
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-! Let p denote nearest-point projection onto a compact convex set.
The normal extension of f agrees with f there and sends x to f(p x)+x−p x
outside. For a polytope, a target sufficiently far in the direction of
a vertex of maximal norm has precisely one preimage. -/
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The variational inequality defining the nearest point. -/
structure Projection (K : Set E) where
  proj : E → E
  mem : ∀ x, proj x ∈ K
  normal : ∀ x, ∀ v ∈ K, ⟪x-proj x,v-proj x⟫_ℝ ≤ 0

theorem projection_exists {K : Set E} (compact : IsCompact K) (convex : Convex ℝ K)
    (ne : K.Nonempty) : Nonempty (Projection K) := by
  choose p hp hdist using exists_norm_eq_iInf_of_complete_convex ne compact.isComplete convex
  exact ⟨⟨p,hp,fun x => (norm_eq_iInf_iff_real_inner_le_zero convex (hp x)).1 (hdist x)⟩⟩

variable {K : Set E}

private theorem comparison {x y p q : E} (hp : ⟪x-p,q-p⟫_ℝ ≤ 0) (hq : ⟪y-q,p-q⟫_ℝ ≤ 0) :
    ‖p-q‖ ≤ ‖x-y‖ := by
  have hp' : 0 ≤ ⟪x-p,p-q⟫_ℝ := by
    rw [← neg_sub p q, inner_neg_right] at hp
    exact neg_nonpos.mp hp
  have split : x-y = (x-p) + (p-q) - (y-q) := by abel
  have h := real_inner_le_norm (x-y) (p-q)
  have lower : ‖p-q‖*‖p-q‖ ≤ ⟪x-y,p-q⟫_ℝ := by
    rw [split,inner_sub_left,inner_add_left,real_inner_self_eq_norm_mul_norm]
    linarith
  by_cases hzero : p-q = 0
  · simp [hzero]
  exact le_of_mul_le_mul_right (lower.trans h) (norm_pos_iff.mpr hzero)

theorem Projection.lipschitz (p : Projection K) : LipschitzWith 1 p.proj := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [dist_eq_norm] using comparison (p.normal x _ (p.mem y)) (p.normal y _ (p.mem x))

/-- Every displacement in the normal cone at v projects back to v. -/
theorem Projection.eq_of_normal (p : Projection K) {x v : E} (hv : v ∈ K)
    (h : ∀ w ∈ K, ⟪x-v,w-v⟫_ℝ ≤ 0) : p.proj x = v := by
  have comp := comparison (p.normal x v hv) (h _ (p.mem x))
  rw [sub_self,norm_zero] at comp
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm comp (norm_nonneg _)))

theorem Projection.fixes (p : Projection K) {x : E} (hx : x ∈ K) : p.proj x = x :=
  p.eq_of_normal hx (by simp)

noncomputable def extension (p : Projection K) (f : E → E) (x : E) := f (p.proj x) + (x-p.proj x)

theorem extension_eq (p : Projection K) (f : E → E) {x : E} (hx : x ∈ K) :
    extension p f x = f x := by simp [extension,p.fixes hx]

private theorem extension_continuous (p : Projection K) (f : E → E) (hf : ContinuousOn f K) :
    Continuous (extension p f) := by
  have comp : Continuous (fun x => f (p.proj x)) :=
    continuous_iff_continuousOn_univ.mpr (hf.comp p.lipschitz.continuous.continuousOn (fun x _ => p.mem x))
  exact comp.add (continuous_id.sub p.lipschitz.continuous)

theorem extension_closed (p : Projection K) (compact : IsCompact K) (f : E → E)
    (hf : ContinuousOn f K) : IsClosedMap (extension p f) := by
  apply DRSelection.Univalence.closed_of_compact_displacement _ (extension_continuous p f hf)
    ((fun z => f z-z) '' K) (compact.image_of_continuousOn (hf.sub continuousOn_id))
  intro x
  exact ⟨p.proj x,p.mem x,by dsimp [extension]; abel⟩

/-- A maximizer of the norm among finitely many generating points is
strictly exposed by its own direction. A ball of any fixed radius can
therefore be translated into the normal cone at this point. -/
theorem vertex_neighborhood (V : Set E) (finite : V.Finite) (ne : V.Nonempty) (B : ℝ) :
    ∃ v ∈ V, ∃ t : ℝ, ∀ z : E, ‖z‖ ≤ B →
      ∀ w ∈ convexHull ℝ V, ⟪t • v + z,w-v⟫_ℝ ≤ 0 := by
  obtain ⟨v,hv,maximal⟩ := finite.isCompact.exists_isMaxOn ne continuous_norm.continuousOn
  have eventuallyAll : ∀ᶠ t : ℝ in atTop, ∀ w ∈ V, ∀ z : E, ‖z‖ ≤ B →
      ⟪t • v + z,w-v⟫_ℝ ≤ 0 := by
    apply finite.eventually_all.mpr
    intro w hw
    by_cases eq : w = v
    · subst w
      simp
    have nv : ‖w‖ ≤ ‖v‖ := maximal hw
    have sp : 0 < ‖w-v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr eq))
    rw [norm_sub_sq_real,real_inner_comm v w] at sp
    have neg : ⟪v,w-v⟫_ℝ < 0 := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖v‖, norm_nonneg w,norm_nonneg v,
        mul_nonneg (sub_nonneg.mpr nv) (add_nonneg (norm_nonneg v) (norm_nonneg w))]
    filter_upwards [eventually_ge_atTop ((B * ‖w-v‖) / (- ⟪v,w-v⟫_ℝ))] with t ht
    intro z hz
    have mult := (div_le_iff₀ (neg_pos.mpr neg)).mp ht
    have bound := (real_inner_le_norm z (w-v)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    rw [inner_add_left,real_inner_smul_left]
    linarith
  obtain ⟨t,ht⟩ := eventuallyAll.exists
  refine ⟨v,hv,t,fun z hz w hw => ?_⟩
  let l : E →ₗ[ℝ] ℝ := innerₛₗ ℝ (t • v + z)
  have sub : convexHull ℝ V ⊆ {u | l u ≤ l v} := by
    apply convexHull_min _ (convex_halfSpace_le l.isLinear (l v))
    intro u hu
    have b := ht u hu z hz
    rw [inner_sub_right] at b
    exact sub_nonpos.mp b
  rw [inner_sub_right]
  exact sub_nonpos.mpr (sub hw)

/-- The normal extension has an explicitly isolated fiber sufficiently far
toward an exposed vertex. Compactness bounds the displacement of every
possible preimage of that target. -/
theorem extension_unique_fiber (V : Set E) (finite : V.Finite) (ne : V.Nonempty)
    (p : Projection (convexHull ℝ V)) (f : E → E) (hf : ContinuousOn f (convexHull ℝ V)) :
    ∃ y, ∃! x, extension p f x = y := by
  have compact := finite.isCompact_convexHull
  obtain ⟨B,_,bound⟩ := (compact.image_of_continuousOn (continuousOn_id.sub hf)).isBounded.exists_pos_norm_le
  have bnd (u : E) (hu : u ∈ convexHull ℝ V) : ‖u-f u‖ ≤ B := bound _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,t,normal⟩ := vertex_neighborhood V finite ne B
  have vK := subset_convexHull ℝ V hv
  let y := v + t • v
  have proj (z : E) (hz : ‖z‖ ≤ B) : p.proj (y+z) = v := by
    apply p.eq_of_normal vK
    have eq : y+z-v = t • v+z := by dsimp [y]; abel
    simpa only [eq] using normal z hz
  refine ⟨y,y + (v-f v),?_,?_⟩
  · change f (p.proj (y + (v-f v))) + (y + (v-f v)-p.proj (y + (v-f v))) = y
    rw [proj _ (bnd v vK)]
    abel
  intro x hx
  have hx' : x = y + (p.proj x - f (p.proj x)) := by
    change f (p.proj x) + (x-p.proj x) = y at hx
    rw [← hx]
    abel
  have px : p.proj x = v := calc
    p.proj x = p.proj (y + (p.proj x - f (p.proj x))) := congrArg _ hx'
    _ = v := proj _ (bnd _ (p.mem x))
  rwa [px] at hx'

/-- Global identification on a polytope follows once local invertibility of
the normal extension has been established, including at face interfaces. -/
theorem injective_on_of_local_normal (V : Set E) (finite : V.Finite) (ne : V.Nonempty)
    (p : Projection (convexHull ℝ V)) (f : E → E) (hf : ContinuousOn f (convexHull ℝ V))
    (loc : IsLocalHomeomorph (extension p f)) : InjOn f (convexHull ℝ V) := by
  letI : PathConnectedSpace E := IsTopologicalAddGroup.pathConnectedSpace
  have inj := DRSelection.Univalence.injective_of_unique_fiber _ loc
    (extension_closed p finite.isCompact_convexHull f hf) (extension_unique_fiber V finite ne p f hf)
  intro x hx y hy eq
  apply inj
  rwa [extension_eq p f hx,extension_eq p f hy]

end DRSelection.PolytopeNormal
