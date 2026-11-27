import SmoothFaceReduction
import PolytopeGlobalUnivalence
import LocalJacobianExtension
import UniformPositiveDet
import PerturbedIdentification

open Set Filter
open scoped Topology InnerProductSpace
open DRSelection.PolytopeNormal
noncomputable section
namespace DRSelection.Univalence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem strict_boundary_identification (K : Set E) (f : E → E)
    (compact : IsCompact K) (convex : Convex ℝ K) (smooth : ∀ u ∈ K, ContDiffAt ℝ 1 f u)
    (detpos : ∀ u ∈ K, 0 < (fderiv ℝ f u).det)
    (tangent : ∀ u ∈ K, TangentPositiveAt K (fun y v => ⟪v,fderiv ℝ f y v⟫_ℝ) u)
    {x z : E} (hx : x ∈ interior K) (hz : z ∈ K) (eq : f z = f x) : z = x := by
  obtain ⟨J,U,cj,op,inside,der⟩ := jacobian_extension_near_compact compact f smooth
  obtain ⟨V,kV,vu,faces⟩ := smooth_boundary_face_reduction J cj compact ⟨x,hx⟩ convex op inside
    (fun u hu => (der u (inside hu)).2.symm ▸ detpos u hu) (by
      intro u hu l v l1 v1 lv norm
      change 0 < ⟪v,J u v⟫_ℝ
      rw [(der u (inside hu)).2]
      exact tangent u hu l v l1 v1 lv norm)
  have positive : PositiveFaces V f := by
    intro i y hy
    have sub : y ∈ convexHull ℝ (V:Set E) :=
      convexHull_mono (fun v hv => ((Finset.mem_powerset.mp i.val.property) hv)) hy
    have pos := faces i y hy
    rw [(der y (vu sub)).2] at pos
    exact pos
  exact identified_on_polytope V f (fun u hu => (der u (vu hu)).1) positive
    (interior_mono kV hx) (kV hz) eq

/-- The compact convex, smooth-boundary clause of Lemma A.4. On the
boundary of a smooth body the kernel of a supporting normal is exactly
the tangent space. Nonnegativity of the Jacobian quadratic form there,
together with a positive full determinant throughout the body, identifies
every interior parameter against all admissible alternatives. -/
theorem smooth_boundary_identification (K : Set E) (f : E → E)
    (compact : IsCompact K) (convex : Convex ℝ K) (smooth : ∀ u ∈ K, ContDiffAt ℝ 1 f u)
    (detpos : ∀ u ∈ K, 0 < (fderiv ℝ f u).det)
    (tangent : ∀ u ∈ K, ∀ (l : E →L[ℝ] ℝ) (v : E), ‖l‖ = 1 → ‖v‖ = 1 → l v = 0 →
      (∀ z ∈ K, l z ≤ l u) → 0 ≤ ⟪v,fderiv ℝ f u v⟫_ℝ)
    {x z : E} (hx : x ∈ interior K) (hz : z ∈ K) (eq : f z = f x) : z = x := by
  let A := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap (detpos x (interior_subset hx)).ne').toContinuousLinearEquiv
  apply identify_from_positive_perturbations K f hx hz A
    ((smooth x (interior_subset hx)).hasStrictFDerivAt (by norm_num)) _ eq
  have band := eventual_positive_det_add_id K compact (fderiv ℝ f)
    (fun u hu => ((smooth u hu).fderiv_right (m:=0) (by norm_num)).continuousAt) detpos
  filter_upwards [band.filter_mono nhdsWithin_le_nhds,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)]
    with t center tp
  let g := fun y : E => f y+t • y
  have sm (u : E) (hu : u ∈ K) : ContDiffAt ℝ 1 g u :=
    (smooth u hu).add (contDiffAt_const.smul contDiffAt_id)
  have der (u : E) (hu : u ∈ K) :
      fderiv ℝ g u = fderiv ℝ f u + t • ContinuousLinearMap.id ℝ E :=
    (((smooth u hu).differentiableAt le_rfl).hasFDerivAt.add
      ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul t)).fderiv
  intro u uin w win e
  apply strict_boundary_identification K g compact convex sm (fun y hy => (der y hy).symm ▸ center y hy) _ uin win e
  intro y hy l v lunit vunit lv normal
  change 0 < ⟪v,fderiv ℝ g y v⟫_ℝ
  rw [der y hy, ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_mul_norm,vunit,mul_one,mul_one]
  exact add_pos_of_nonneg_of_pos (tangent y hy l v lunit vunit lv normal) tp

end DRSelection.Univalence
