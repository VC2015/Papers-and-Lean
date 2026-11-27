import PolytopeNormalMap
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! On a finite convex hull, the normal at a nearest point exposes a set
of vertices. Every such nearest point belongs to the convex hull of those
vertices. Finiteness lets us retain only the faces incident to a given
point of the normal fan when we move to a sufficiently small neighborhood. -/

open Set Filter Metric Submodule
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A support of a convex combination containing the point, chosen to retain
only vertices with positive weight. Every supporting hyperplane at the point
contains these vertices. -/
theorem finite_support (V : Finset E) {u : E} (hu : u ∈ convexHull ℝ (V : Set E)) :
    ∃ S : Finset E, S ⊆ V ∧ u ∈ convexHull ℝ (S : Set E) ∧
      ∀ (n : E) (b : ℝ), (∀ v ∈ V, ⟪n,v⟫_ℝ ≤ b) → ⟪n,u⟫_ℝ = b →
      ∀ v ∈ S, ⟪n,v⟫_ℝ = b := by
  classical
  obtain ⟨w,wn,ws,wu⟩ := Finset.mem_convexHull'.mp hu
  let S := V.filter (fun v => 0 < w v)
  have inactive (v) (hv : v ∈ V) (hn : v ∉ S) : w v = 0 := by
    apply le_antisymm _ (wn v hv)
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨hv,h⟩)
  have sw : ∑ v ∈ S, w v = 1 := (Finset.sum_subset (Finset.filter_subset _ _) inactive).trans ws
  have su : ∑ v ∈ S, w v • v = u := by
    trans ∑ v ∈ V, w v • v
    · apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v hv hn
      simp [inactive v hv hn]
    exact wu
  refine ⟨S,Finset.filter_subset _ _,Finset.mem_convexHull'.mpr ⟨w,fun v hv => (Finset.mem_filter.mp hv).2.le,sw,su⟩,?_⟩
  intro n b bound hnu
  let l : E →ₗ[ℝ] ℝ := innerₛₗ ℝ n
  have zero : ∑ v ∈ S, w v * (b-l v) = 0 := by
    have eq : (∑ v ∈ S, w v * l v) = b := by
      calc
        _ = l (∑ v ∈ S, w v • v) := by simp
        _ = b := su ▸ hnu
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sw,one_mul,eq,sub_self]
  intro v hv
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha =>
    mul_nonneg (Finset.mem_filter.mp ha).2.le (sub_nonneg.mpr (bound a (Finset.mem_filter.mp ha).1)))).mp zero v hv
  exact eq_of_sub_eq_zero (Or.resolve_left (mul_eq_zero.mp term) (ne_of_gt (Finset.mem_filter.mp hv).2)) |>.symm

variable (V : Finset E) (p : Projection (convexHull ℝ (V : Set E)))

open Classical in
noncomputable def exposed (x : E) := V.filter (fun v => ⟪x-p.proj x,v⟫_ℝ = ⟪x-p.proj x,p.proj x⟫_ℝ)

theorem mem_exposed {x v : E} : v ∈ exposed V p x ↔ v ∈ V ∧ ⟪x-p.proj x,v⟫_ℝ = ⟪x-p.proj x,p.proj x⟫_ℝ := by
  classical
  exact Finset.mem_filter

theorem normal_upper (x : E) (v : E) (hv : v ∈ V) : ⟪x-p.proj x,v⟫_ℝ ≤ ⟪x-p.proj x,p.proj x⟫_ℝ := by
  have h := p.normal x v (subset_convexHull ℝ (V : Set E) hv)
  rw [inner_sub_right] at h
  exact sub_nonpos.mp h

theorem mem_hull_exposed (x : E) : p.proj x ∈ convexHull ℝ (exposed V p x : Set E) := by
  obtain ⟨S,sub,mem,face⟩ := finite_support V (p.mem x)
  apply convexHull_mono _ mem
  intro v hv
  exact (mem_exposed V p).mpr ⟨sub hv,face _ _ (normal_upper V p x) rfl _ hv⟩

private theorem center_incident (x : E) :
    ∀ᶠ z in 𝓝 x, p.proj x ∈ convexHull ℝ (exposed V p z : Set E) := by
  classical
  have finite := (V.powerset : Finset (Finset E)).finite_toSet
  have near : ∀ᶠ z in 𝓝 x, ∀ U ∈ (V.powerset : Set (Finset E)),
      p.proj x ∉ convexHull ℝ (U : Set E) → p.proj z ∉ convexHull ℝ (U : Set E) := by
    apply finite.eventually_all.mpr
    intro U _
    by_cases h : p.proj x ∈ convexHull ℝ (U : Set E)
    · exact Eventually.of_forall (fun _ hn => False.elim (hn h))
    have ev := p.lipschitz.continuous.continuousAt
      (U.finite_toSet.isCompact_convexHull.isClosed.isOpen_compl.mem_nhds h)
    change ∀ᶠ z in 𝓝 x, p.proj z ∉ convexHull ℝ (U : Set E) at ev
    exact ev.mono (fun _ hz _ => hz)
  filter_upwards [near] with z hz
  exact Classical.byContradiction (fun h => hz (exposed V p z)
    (Finset.mem_powerset.mpr (fun v hv => ((mem_exposed V p).mp hv).1)) h (mem_hull_exposed V p z))

private theorem exposed_subset_nearby (x : E) : ∀ᶠ z in 𝓝 x, exposed V p z ⊆ exposed V p x := by
  classical
  have c := p.lipschitz.continuous
  have near : ∀ᶠ z in 𝓝 x, ∀ v ∈ (V : Set E), v ∉ exposed V p x → v ∉ exposed V p z := by
    apply V.finite_toSet.eventually_all.mpr
    intro v hv
    by_cases h : v ∈ exposed V p x
    · exact Eventually.of_forall (fun _ hn => False.elim (hn h))
    have neq : ⟪x-p.proj x,v⟫_ℝ ≠ ⟪x-p.proj x,p.proj x⟫_ℝ := fun eq => h ((mem_exposed V p).mpr ⟨hv,eq⟩)
    have a := (continuous_id.sub c).inner (𝕜 := ℝ) (continuous_const (y := v))
    have b := (continuous_id.sub c).inner (𝕜 := ℝ) c
    filter_upwards [(isOpen_ne_fun a b).mem_nhds neq] with z hz _ hx
    exact hz ((mem_exposed V p).mp hx).2
  filter_upwards [near] with z hz v hv
  by_contra h
  exact hz v ((mem_exposed V p).mp hv).1 h hv

theorem exposed_orthogonal (x : E) : x-p.proj x ∈ (vectorSpan ℝ (exposed V p x : Set E))ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  rw [vectorSpan_def] at hv
  refine Submodule.span_induction (fun a ha => ?_) (by simp) (fun a b _ _ ha hb => ?_)
    (fun r a _ ha => ?_) hv
  · obtain ⟨a,ha,b,hb,rfl⟩ := ha
    change ⟪x-p.proj x,a-b⟫_ℝ = 0
    rw [inner_sub_right,((mem_exposed V p).mp ha).2,((mem_exposed V p).mp hb).2,sub_self]
  · simp [inner_add_right,ha,hb]
  · simp [real_inner_smul_right,ha]

/-- F and G are finite vertex sets with p(x) in the convex hull of F.
Near x the active affine space is always spanned by some intermediate
vertex set U with F ⊆ U ⊆ G. The normal x−p(x) is orthogonal to G. -/
theorem incident_face_interval (x : E) :
    ∃ F G : Finset E, F ⊆ G ∧ G ⊆ V ∧ p.proj x ∈ convexHull ℝ (F : Set E) ∧
      x-p.proj x ∈ (vectorSpan ℝ (G : Set E))ᗮ ∧
      ∀ᶠ z in 𝓝 x, F ⊆ exposed V p z ∧ exposed V p z ⊆ G ∧
        p.proj x ∈ convexHull ℝ (exposed V p z : Set E) := by
  classical
  obtain ⟨F,FV,inside,supporting⟩ := finite_support V (p.mem x)
  have inc (z : E) (atCenter : p.proj x ∈ convexHull ℝ (exposed V p z : Set E)) :
      F ⊆ exposed V p z := by
    let l : E →ₗ[ℝ] ℝ := innerₛₗ ℝ (z-p.proj z)
    let b := l (p.proj z)
    have equal : l (p.proj x) = b := by
      apply (convexHull_min (t := {v | l v = b}) (fun v hv => ((mem_exposed V p).mp hv).2) _ atCenter)
      exact convex_hyperplane l.isLinear _
    intro v hv
    exact (mem_exposed V p).mpr ⟨FV hv,supporting _ b (normal_upper V p z) equal v hv⟩
  refine ⟨F,exposed V p x,inc x (mem_hull_exposed V p x),fun _ hv => ((mem_exposed V p).mp hv).1,
    inside,exposed_orthogonal V p x,?_⟩
  filter_upwards [center_incident V p x,exposed_subset_nearby V p x] with z hc hs
  exact ⟨inc z hc,hs,hc⟩

end DRSelection.PolytopeNormal
