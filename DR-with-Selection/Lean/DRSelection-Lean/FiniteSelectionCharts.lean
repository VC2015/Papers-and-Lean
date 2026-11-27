import OrientedHalfspaces

/-! At a regular interface a continuous finite affine selection has a single
active formula on each open half-ball. Agreement on their shared hyperplane
makes the two normal derivatives coincide in tangent directions. This is all
that the oriented two-piece inverse needs. -/
open Set Filter
open scoped NNReal Topology
noncomputable section
namespace DRSelection.OrientedSeam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def normalDerivative (J C : E →L[ℝ] E) : E →L[ℝ] E := J.comp C + ContinuousLinearMap.id ℝ E - C

private theorem tangent_agreement (x : E) (P : E → E) (C D : E →L[ℝ] E) (b c : E) (n : E →L[ℝ] ℝ)
    (patch : ∀ᶠ z in 𝓝 x, (0 ≤ n (z-x) → P z = C z + b) ∧ (n (z-x) ≤ 0 → P z = D z+c))
    (v : E) (hv : n v = 0) : C v = D v := by
  have atx := patch.self_of_nhds
  simp only [sub_self,map_zero,le_refl,true_implies] at atx
  have path : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    have ct : Continuous (fun t : ℝ => x+t • v) := continuous_const.add (continuous_id.smul continuous_const)
    simpa using (ct.continuousAt (x := (0:ℝ))).tendsto
  have eqnear := path.eventually patch
  have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (Filter.Eventually.and gt
    (eqnear.filter_mono nhdsWithin_le_nhds)).exists
  have hzero : n (x+t • v-x) = 0 := by simp [show x+t • v-x=t • v by abel,hv]
  have eq := (h.1 hzero.ge).symm.trans (h.2 hzero.le)
  have eq₀ := atx.1.symm.trans atx.2
  rw [map_add,map_smul,map_add,map_smul] at eq
  have he : t • C v = t • D v := by
    have h₁ : C x+t • C v+b = C x+b+t • C v := by abel
    have h₂ : D x+t • D v+c = D x+c+t • D v := by abel
    rw [h₁,h₂,eq₀] at eq
    exact add_left_cancel eq
  exact smul_right_injective E ht.ne' he

/-- In a neighborhood of an interface, suppose the projection takes one
affine formula on each closed half-ball. Positivity for the two ordinary
normal derivatives gives a local homeomorphism for the nonlinear normal map.
No differentiability of the projection on the interface is assumed. -/
theorem affine_selection_seam_chart (f P : E → E) {k : ℝ≥0} (hP : LipschitzWith k P)
    (x : E) (J : E →L[ℝ] E) (df : HasStrictFDerivAt f J (P x))
    (n : E →L[ℝ] ℝ) (normal : ∃ v, n v=1)
    (C D : E →L[ℝ] E) (b c : E)
    (posC : 0 < LinearMap.det (normalDerivative J C).toLinearMap)
    (posD : 0 < LinearMap.det (normalDerivative J D).toLinearMap)
    (patch : ∀ᶠ z in 𝓝 x, (0 ≤ n (z-x) → P z = C z+b) ∧ (n (z-x) ≤ 0 → P z = D z+c)) :
    ∃ e : PartialHomeomorph E E, x ∈ e.source ∧ (fun z => f (P z) + (z-P z)) = e := by
  let A := (LinearMap.equivOfDetNeZero (normalDerivative J D).toLinearMap posD.ne').toContinuousLinearEquiv
  let B := (LinearMap.equivOfDetNeZero (normalDerivative J C).toLinearMap posC.ne').toContinuousLinearEquiv
  have hag (z : E) (hz : n z=0) : A z = B z := by
    change J (D z)+z-D z = J (C z)+z-C z
    rw [tangent_agreement x P C D b c n patch z hz]
  let y := J (P x)+(x-P x)
  apply two_halfspaces_normal_chart f P hP x y J df n A B normal hag posD posC 0
  have atx := patch.self_of_nhds
  simp only [sub_self,map_zero,le_refl,true_implies] at atx
  filter_upwards [patch] with z hz
  rw [affinePieces,add_zero]
  by_cases h : n (z-x) ≤ 0
  · simp only [if_pos h, y, atx.2, hz.2 h]
    change J (D x+c) + (x-(D x+c)) + (J (D (z-x)) + (z-x)-D (z-x)) = J (D z+c)+(z-(D z+c))
    simp only [map_sub,map_add]
    abel
  · simp only [if_neg h,y,atx.1,hz.1 (le_of_not_ge h)]
    change J (C x+b) + (x-(C x+b)) + (J (C (z-x)) + (z-x)-C (z-x)) = J (C z+b)+(z-(C z+b))
    simp only [map_sub,map_add]
    abel

/-- A single active affine formula needs just its own normal determinant. -/
theorem affine_selection_cell_chart (f P : E → E) (x : E)
    (J : E →L[ℝ] E) (df : HasStrictFDerivAt f J (P x)) (C : E →L[ℝ] E) (b : E)
    (pos : 0 < LinearMap.det (normalDerivative J C).toLinearMap)
    (patch : ∀ᶠ z in 𝓝 x, P z = C z+b) :
    ∃ e : PartialHomeomorph E E, x ∈ e.source ∧ (fun z => f (P z) + (z-P z)) = e := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp : HasStrictFDerivAt P C x := (C.hasStrictFDerivAt.add_const b).congr_of_eventuallyEq (patch.mono (fun _ h => h.symm))
  let N := fun z => f (P z)+(z-P z)
  let A := (LinearMap.equivOfDetNeZero (normalDerivative J C).toLinearMap pos.ne').toContinuousLinearEquiv
  have dh : HasStrictFDerivAt N (A : E →L[ℝ] E) x := by
    have d := (df.comp x hp).add ((hasStrictFDerivAt_id (𝕜:=ℝ) x).sub hp)
    convert d using 1
    ext v
    change J (C v)+v-C v = J (C v)+(v-C v)
    abel
  exact ⟨dh.toPartialHomeomorph N,dh.mem_toPartialHomeomorph_source,dh.toPartialHomeomorph_coe.symm⟩

end DRSelection.OrientedSeam
