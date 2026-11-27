import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Strict positivity of the determinant on a compact set leaves room for
a small identity perturbation, uniformly over the whole parameter set. -/
open Filter Set
open scoped Topology
namespace DRSelection.Univalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eventual_positive_det_add_id (K : Set E) (hc : IsCompact K)
    (J : E → (E →L[ℝ] E)) (cont : ∀ x ∈ K, ContinuousAt J x)
    (pos : ∀ x ∈ K, 0 < (J x).det) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < (J x + t • ContinuousLinearMap.id ℝ E).det := by
  let S : Set (ℝ × E) := {p | 0 < (J p.2 + p.1 • ContinuousLinearMap.id ℝ E).det}
  have close (x : E) (hx : x ∈ K) : S ∈ (𝓝 (0:ℝ)) ×ˢ 𝓝 x := by
    rw [← nhds_prod_eq]
    have h : ContinuousAt (fun p : ℝ × E => J p.2 + p.1 • ContinuousLinearMap.id ℝ E) (0,x) :=
      ((cont x hx).comp continuous_snd.continuousAt).add (continuous_fst.smul continuous_const).continuousAt
    have d := ContinuousLinearMap.continuous_det.continuousAt.comp h
    apply d
    apply Ioi_mem_nhds
    simpa using pos x hx
  obtain ⟨T,hT,U,hU,hprod⟩ := Filter.mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall close)
  filter_upwards [hT] with t ht
  intro x hx
  exact hprod (a := (t,x)) ⟨ht,(subset_of_mem_nhdsSet hU) hx⟩
end DRSelection.Univalence
