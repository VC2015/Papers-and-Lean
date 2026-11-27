import PolytopeGlobalUnivalence
import LocalJacobianExtension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Function Topology AffineMap
noncomputable section
namespace DRSelection.PolytopeNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem homothety_close (c : E) {x : E} :
    Tendsto (fun p : ℝ × E => homothety c p.1 p.2) (𝓝 ((1:ℝ),x)) (𝓝 x) := by
  have ct : Continuous (fun p : ℝ × E => p.1 • (p.2-c)+c) :=
    (continuous_fst.smul (continuous_snd.sub continuous_const)).add continuous_const
  simpa only [homothety_apply, vsub_eq_sub, vadd_eq_add, one_smul, sub_add_cancel] using
    (ct.continuousAt (x:=((1:ℝ),x))).tendsto

omit [FiniteDimensional ℝ E] in
private theorem normalized_derivative (f : E → E) (c : E) (t : ℝ) (nt : t ≠ 0) (z : E)
    (h : DifferentiableAt ℝ f (homothety c t z)) :
    fderiv ℝ (fun u => t⁻¹ • f (homothety c t u)) z = fderiv ℝ f (homothety c t z) := by
  let J := fderiv ℝ f (homothety c t z)
  have dh : HasFDerivAt (fun u => homothety c t u) (t • ContinuousLinearMap.id ℝ E) z :=
    ((((hasFDerivAt_id z).sub_const c).const_smul t).add_const c)
  have df := ((h.hasFDerivAt.comp z dh).const_smul t⁻¹).fderiv
  calc
    _ = t⁻¹ • J.comp (t • ContinuousLinearMap.id ℝ E) := df
    _ = _ := by
      ext v
      simp [ContinuousLinearMap.comp_apply,smul_smul,nt,J]

/-- A slight dilation moves all competing parameters into the interior
in parameter coordinates. Compactness of the finitely many faces preserves
their determinant inequalities under that dilation. Thus the uniqueness
result for an interior truth also separates any two boundary parameters. -/
theorem univalent_on_closed_polytope (V : Finset E) (f : E → E)
    (smooth : ∀ x ∈ convexHull ℝ (V : Set E), ContDiffAt ℝ 1 f x)
    (pos : PositiveFaces V f) (full : (interior (convexHull ℝ (V : Set E))).Nonempty) :
    InjOn f (convexHull ℝ (V : Set E)) := by
  classical
  obtain ⟨c,hc⟩ := full
  let K := convexHull ℝ (V : Set E)
  have hk : IsCompact K := V.finite_toSet.isCompact_convexHull
  obtain ⟨J,U,cJ,oU,kU,actual⟩ :=
    DRSelection.Univalence.jacobian_extension_near_compact hk f smooth
  have homU : ∀ᶠ t in 𝓝 (1:ℝ), ∀ z ∈ K, homothety c t z ∈ U :=
    hk.eventually_forall_of_forall_eventually fun z hz =>
      (homothety_close c (x:=z)).eventually (oU.mem_nhds (kU hz))
  have byFace (i : Face V) : ∀ᶠ t in 𝓝 (1:ℝ), ∀ z ∈ i.hull,
      0 < (i.tangent.orthogonalProjection.comp ((J (homothety c t z)).comp i.tangent.subtypeL)).det := by
    have ci : Continuous (fun z => (i.tangent.orthogonalProjection.comp ((J z).comp i.tangent.subtypeL)).det) :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp (cJ.clm_comp continuous_const))
    apply i.vertices.finite_toSet.isCompact_convexHull.eventually_forall_of_forall_eventually
    intro z hz
    have zk : z ∈ K := convexHull_mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp i.val.property)) hz
    have ge : 0 < (i.tangent.orthogonalProjection.comp ((J z).comp i.tangent.subtypeL)).det := by
      rw [(actual z (kU zk)).2]
      exact pos i z hz
    exact (ci.continuousAt.tendsto.comp (homothety_close c (x:=z))).eventually (Ioi_mem_nhds ge)
  have allGood : ∀ᶠ t in 𝓝 (1:ℝ), (∀ z ∈ K, homothety c t z ∈ U) ∧
      ∀ i : Face V, ∀ z ∈ i.hull,
      0 < (i.tangent.orthogonalProjection.comp ((J (homothety c t z)).comp i.tangent.subtypeL)).det :=
    homU.and (Filter.eventually_all.mpr byFace)
  have above : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs,hfaces⟩ := (above.and
    (allGood.filter_mono nhdsWithin_le_nhds)).exists
  have tn : t ≠ 0 := (zero_lt_one.trans ht).ne'
  let g : E → E := fun z => t⁻¹ • f (homothety c t z)
  have gs : ∀ z ∈ K, ContDiffAt ℝ 1 g z := by
    intro z hz
    have ds := (actual _ (hs z hz)).1
    exact contDiffAt_const.smul (ds.comp z (((contDiffAt_const.smul
      (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const) :
        ContDiffAt ℝ 1 (fun u => t • (u-c)+c) z))
  have pg : PositiveFaces V g := by
    intro i z hz
    have zk : z ∈ K := convexHull_mono (Finset.coe_subset.mpr (Finset.mem_powerset.mp i.val.property)) hz
    have dr := normalized_derivative f c t tn z ((actual _ (hs z zk)).1.differentiableAt (by norm_num))
    change fderiv ℝ g z = _ at dr
    rw [dr,← (actual _ (hs z zk)).2]
    exact hfaces i z hz
  intro x hx y hy eq
  have includeK := (convex_convexHull ℝ (V : Set E)).closure_subset_image_homothety_interior_of_one_lt hc t ht
  obtain ⟨a,ha,ax⟩ := includeK (subset_closure hx)
  obtain ⟨b,hb,by'⟩ := includeK (subset_closure hy)
  have same : g b = g a := by simp [g,ax,by',eq]
  have me := identified_on_polytope V g gs pg ha (interior_subset hb) same
  simpa only [ax,by'] using congrArg (homothety c t) me.symm

/-- A fixed projection with positive face determinants identifies the original
moment vector at every parameter in the closed polytope. -/
theorem univalent_projected_moments {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (V : Finset E) (M : E → W) (R : W →L[ℝ] E)
    (smooth : ∀ x ∈ convexHull ℝ (V : Set E), ContDiffAt ℝ 1 M x)
    (pos : PositiveFaces V (fun x => R (M x)))
    (full : (interior (convexHull ℝ (V : Set E))).Nonempty) :
    InjOn M (convexHull ℝ (V : Set E)) := by
  intro x hx y hy h
  exact univalent_on_closed_polytope V _ (fun x hx => R.contDiff.contDiffAt.comp x (smooth x hx))
    pos full hx hy (congrArg R h)

end DRSelection.PolytopeNormal
