import TangentPolytope
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Metric Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace DRSelection.Univalence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Positivity of the quadratic form implies positivity of the determinant
even for a nonsymmetric derivative. Join it to the identity by a segment
of nonsingular linear operators. -/
theorem determinant_positive_of_quadratic (J : E →L[ℝ] E)
    (positive : ∀ v : E, v ≠ 0 → 0 < ⟪v,J v⟫_ℝ) : 0 < J.det := by
  let H (t : ℝ) := (1-t) • ContinuousLinearMap.id ℝ E + t • J
  have cj : Continuous H :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have cd : Continuous (fun t => (H t).det) := ContinuousLinearMap.continuous_det.comp cj
  have h0 : (H 0).det = 1 := by simp only [H,sub_zero,one_smul,zero_smul,add_zero]; exact LinearMap.det_id
  have h1 : (H 1).det = J.det := by simp [H]
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (H t).det ≠ 0 := by
    intro zero
    have ker := LinearMap.bot_lt_ker_of_det_eq_zero zero
    obtain ⟨v,vk,vn⟩ := SetLike.exists_of_lt ker
    have nonz : v ≠ 0 := vn
    have v0 : H t v = 0 := vk
    have qi := real_inner_self_pos.mpr nonz
    have qj := positive v nonz
    have eq : (1-t)*⟪v,v⟫_ℝ + t*⟪v,J v⟫_ℝ = 0 := by
      calc
        _ = ⟪v,H t v⟫_ℝ := by simp [H,inner_add_right,real_inner_smul_right]
        _ = 0 := by rw [v0,inner_zero_right]
    by_cases ht0 : t = 0
    · simp [ht0] at eq; exact nonz eq
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) qi.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) qj)).ne' eq
  apply lt_of_not_ge
  intro no
  have iv := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) cd.continuousOn
  obtain ⟨t,ht,zero⟩ := iv (show 0 ∈ Icc (H 1).det (H 0).det by rw [h1,h0]; exact ⟨no,zero_le_one⟩)
  exact nz t ht zero

/-- Positivity on the tangent hyperplane implies all projected determinants
required by faces whose directions are contained in that hyperplane. -/
theorem face_compression_positive (J : E →L[ℝ] E) (l : E →L[ℝ] ℝ)
    (h : ∀ v : E, ‖v‖ = 1 → l v = 0 → 0 < ⟪v,J v⟫_ℝ)
    (V : Submodule ℝ E) (contained : V ≤ LinearMap.ker l.toLinearMap) :
    0 < (V.orthogonalProjection.comp (J.comp V.subtypeL)).det := by
  apply determinant_positive_of_quadratic
  intro v vn
  have pos : 0 < ‖(v:E)‖ := norm_pos_iff.mpr (by exact fun e => vn (Subtype.ext e))
  let s := ‖(v:E)‖⁻¹
  have hs : 0 < s := inv_pos.mpr pos
  have unit : ‖s • (v:E)‖ = 1 := (norm_smul_of_nonneg hs.le _).trans (inv_mul_cancel₀ pos.ne')
  have zero : l (v:E) = 0 := contained v.property
  have ok := h (s • (v:E)) unit (by simp [zero])
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at ok
  have final := pos_of_mul_pos_right (pos_of_mul_pos_right ok hs.le) hs.le
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.inner_orthogonalProjection_eq_of_mem_left] using final

/-- The smooth-boundary determinant and tangential hypotheses are
inherited by a compact polytope containing the body. Every proper
face lies in an active wall, including where several walls meet. -/
theorem smooth_to_face_criteria {K U : Set E} (J : E → E →L[ℝ] E) (cj : Continuous J)
    (hk : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K) (uo : IsOpen U) (ku : K ⊆ U)
    (orientation : ∀ x ∈ K, 0 < (J x).det)
    (positive : ∀ x ∈ K, TangentPositiveAt K (fun y v => ⟪v,J y v⟫_ℝ) x) :
    ∃ S : Finset (SupportWall K), K ⊆ outerPolytope S ∧ outerPolytope S ⊆ U ∧
      IsCompact (outerPolytope S) ∧ (∀ x ∈ outerPolytope S, 0 < (J x).det) ∧
      ∀ x ∈ outerPolytope S, ∀ w ∈ S, w.normal x = w.normal w.foot →
      ∀ V : Submodule ℝ E, V ≤ LinearMap.ker w.normal.toLinearMap →
        0 < (V.orthogonalProjection.comp ((J x).comp V.subtypeL)).det := by
  have cq : Continuous (fun t : E × E => ⟪t.2,J t.1 t.2⟫_ℝ) :=
    continuous_snd.inner ((cj.comp continuous_fst).clm_apply continuous_snd)
  obtain ⟨S,inc,inU,compact,faces⟩ := tangent_positive_polytope _ cq hk hne hc
    (uo.inter (isOpen_lt continuous_const (ContinuousLinearMap.continuous_det.comp cj)))
    (fun x hx => ⟨ku hx,orientation x hx⟩) positive
  exact ⟨S,inc,fun _ h => (inU h).1,compact,fun _ h => (inU h).2,
    fun x hx w ws active => face_compression_positive _ _ (faces x hx w ws active)⟩

end DRSelection.Univalence
