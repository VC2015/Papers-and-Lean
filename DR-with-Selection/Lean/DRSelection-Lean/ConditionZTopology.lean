import UniformScoreConsistency
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Metric
open scoped Topology
namespace DRSelection.ConditionZ

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {K : Set E} {T : Set ℝ} {Ψ : ℝ × E → F} {θ : ℝ → E}

/-- The admissible coefficient values giving level `x` at threshold `t`. -/
noncomputable def level (K : Set E) (Ψ : ℝ × E → F) (t : ℝ) (x : F) : Set E :=
  {u | u ∈ K ∧ Ψ (t,u) = x}

private theorem continuous_on_subtype (hΨ : ContinuousOn Ψ (T ×ˢ K)) :
    ContinuousOn (fun p : T × E => Ψ (p.1,p.2)) (univ ×ˢ K) := by
  apply hΨ.comp
  · exact ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  · intro p hp
    exact ⟨p.1.property,hp.2⟩

theorem root_continuous (hT : IsCompact T) (hK : IsCompact K)
    (hΨ : ContinuousOn Ψ (T ×ˢ K))
    (hθ : ∀ t ∈ T, θ t ∈ K ∧ Ψ (t,θ t) = 0)
    (hu : ∀ t ∈ T, ∀ u ∈ K, Ψ (t,u) = 0 → u = θ t) : ContinuousOn θ T := by
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  exact continuousOn_iff_continuous_restrict.mpr
    (StochasticZ.continuous_unique_root K hK _ (continuous_on_subtype hΨ) (T.restrict θ)
      (fun t => hθ t t.property) (fun t => hu t t.property))

/-- A compact root curve in the interior has a single positive radius whose
closed balls lie in the parameter set. Their union is compact. -/
theorem compact_tube [ProperSpace E] (hT : IsCompact T) (hc : ContinuousOn θ T)
    (hint : ∀ t ∈ T, θ t ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (⋃ t ∈ T, closedBall (θ t) δ) ∧
      (⋃ t ∈ T, closedBall (θ t) δ) ⊆ K := by
  have hk := hT.image_of_continuousOn hc
  obtain ⟨δ,hδ,hsub⟩ := hk.exists_cthickening_subset_open isOpen_interior (Set.image_subset_iff.mpr hint)
  have eq : cthickening δ (θ '' T) = ⋃ t ∈ T, closedBall (θ t) δ := by
    rw [hk.cthickening_eq_biUnion_closedBall hδ.le, biUnion_image]
  exact ⟨δ,hδ,eq ▸ hk.cthickening,eq ▸ hsub.trans interior_subset⟩

omit [NormedAddCommGroup E] in
theorem zero_level (hθ : ∀ t ∈ T, θ t ∈ K ∧ Ψ (t,θ t) = 0)
    (hu : ∀ t ∈ T, ∀ u ∈ K, Ψ (t,u) = 0 → u = θ t) {t : ℝ} (ht : t ∈ T) :
    level K Ψ t 0 = {θ t} := by
  ext u
  exact ⟨fun h => hu t ht u h.1 h.2, fun h => (mem_singleton_iff.mp h) ▸ hθ t ht⟩

/-- If a level is attained, every point of its fiber is uniformly close to the
unique zero for the same threshold as the level tends to zero. Both directions
of the Hausdorff bound follow because the zero fiber is a singleton. -/
theorem inverse_on_attained_levels (hT : IsCompact T) (hK : IsCompact K)
    (hΨ : ContinuousOn Ψ (T ×ˢ K)) (hθ : ∀ t ∈ T, θ t ∈ K ∧ Ψ (t,θ t) = 0)
    (hu : ∀ t ∈ T, ∀ u ∈ K, Ψ (t,u) = 0 → u = θ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ T, ∀ x : F, ‖x‖ < δ → (level K Ψ t x).Nonempty →
      hausdorffDist (level K Ψ t x) (level K Ψ t 0) < ε := by
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  obtain ⟨δ,hδ,hgap⟩ := StochasticZ.uniform_score_gap K hK _ (continuous_on_subtype hΨ)
    (T.restrict θ) (fun t => hθ t t.property) (fun t => hu t t.property) (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro t ht x hx hn
  have near (u : E) (hm : u ∈ level K Ψ t x) : dist u (θ t) ≤ ε/2 := by
    apply le_of_lt
    by_contra! far
    have bad := hgap ⟨t,ht⟩ u hm.1 far
    change δ ≤ ‖Ψ (t,u)‖ at bad
    exact (not_le.mpr hx) (hm.2 ▸ bad)
  rw [zero_level hθ hu ht]
  apply lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · exact fun u hm => ⟨θ t,rfl,near u hm⟩
  · rintro _ rfl
    obtain ⟨u,hm⟩ := hn
    exact ⟨u,hm,dist_comm u _ ▸ near u hm⟩

omit [NormedAddCommGroup E] in
/-- Local solvability of perturbed score equations is uniform along a compact
threshold set. In particular, all sufficiently small target levels are attained. -/
theorem uniformly_attained (hT : IsCompact T)
    (localSol : ∀ t ∈ T, ∀ᶠ p : ℝ × F in 𝓝 (t,0), (level K Ψ p.1 p.2).Nonempty) :
    ∃ δ > 0, ∀ t ∈ T, ∀ x : F, ‖x‖ < δ → (level K Ψ t x).Nonempty := by
  have ev : ∀ᶠ x : F in 𝓝 0, ∀ t ∈ T, (level K Ψ t x).Nonempty := by
    apply hT.eventually_forall_of_forall_eventually
    intro t ht
    exact (continuous_swap.continuousAt (x := (0,t))).tendsto.eventually (localSol t ht)
  obtain ⟨δ,hδ,hle⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨δ,hδ,fun t ht x hx => hle (by simpa using hx : dist x 0 < δ) t ht⟩

end DRSelection.ConditionZ
