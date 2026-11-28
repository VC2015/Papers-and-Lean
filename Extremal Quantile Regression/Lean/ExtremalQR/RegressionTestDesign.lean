import ExtremalQR.RegressionArgminLaw
import Mathlib.Analysis.Normed.Affine.Convex

/-! A common dense family for all ranks in Theorem 4.1. Removing the type 2
boundary preserves density because the intercept translates every fitted
value by the same amount. The family contains the vertices of a strictly
interior simplex at each rank. -/
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace ExtremalQR.Extreme
noncomputable section

theorem regression_test_design {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace D] [CompactSpace D]
    (X : D → E →L[ℝ] ℝ) (cont : Continuous (fun p : E × D => X p.2 p.1))
    (e : E) (intercept : ∀ d, X d e = 1) (l : ℕ) [Nonempty (Fin l)] :
    ∃ design : ℕ → Fin l × E,
      (∀ i, Dense {z | ∃ j, design j = (i,z)}) ∧
      (∀ j, (∀ d, X d (design j).2 < 0) ∨ ∃ d, 0 < X d (design j).2) ∧
      ∀ i, ∃ (J : Finset ℕ) (r : ℝ), 0 < r ∧
        ball (-e) r ⊆ convexHull ℝ ((fun j => (design j).2) '' (J : Set ℕ)) ∧
        ∀ j ∈ J, (design j).1 = i ∧ ∀ d, X d (design j).2 < 0 := by
  classical
  let N := {z : E | ∀ d, X d z < 0}
  let S := {z : E | z ∈ N ∨ ∃ d, 0 < X d z}
  have op : IsOpen N := by
    have h := isClosedMap_fst_of_compactSpace {p : E × D | 0 ≤ X p.2 p.1} (isClosed_le continuous_const cont)
    convert h.isOpen_compl using 1
    ext z
    simp [N,Set.mem_image,not_exists,not_le]
  have center : -e ∈ N := fun d => by simp [intercept]
  have dense : Dense S := by
    intro z
    by_cases ext : ∃ d, 0 < X d z
    · exact subset_closure (Or.inr ext : z ∈ S)
    let t := fun n : ℕ => ((n:ℝ)+1)⁻¹
    have zero : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have lim : Tendsto (fun n => z-t n • e) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).sub (zero.smul (tendsto_const_nhds (x := e)))
    apply mem_closure_of_tendsto lim
    apply Eventually.of_forall
    intro n
    left
    intro d
    have hn : 0 < t n := inv_pos.mpr (by positivity)
    have hz := le_of_not_gt (fun h => ext ⟨d,h⟩)
    simp only [map_sub,map_smul,intercept,smul_eq_mul,mul_one]
    linarith
  obtain ⟨v,inside,sub⟩ := exists_mem_interior_convexHull_affineBasis (op.mem_nhds center)
  obtain ⟨r,hr,ballsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨T,hT,count,dt⟩ := dense.exists_countable_dense_subset
  let U := T ∪ range v
  have cnt : (univ ×ˢ U : Set (Fin l × E)).Countable := countable_univ.prod (count.union (finite_range v).countable)
  obtain ⟨design,eq⟩ := cnt.exists_eq_range (univ_nonempty.prod (dt.nonempty.mono subset_union_left))
  have hit (i : Fin l) (z) (hz : z ∈ U) : ∃ j, design j = (i,z) := by
    apply Set.mem_range.mp
    rw [← eq]
    exact ⟨mem_univ _,hz⟩
  have mem (j) : (design j).2 ∈ U := (show design j ∈ univ ×ˢ U from eq ▸ mem_range_self j).2
  have vn (b) : v b ∈ N := sub (subset_convexHull ℝ _ (mem_range_self b))
  refine ⟨design,fun i => dt.mono (fun z hz => hit i z (Or.inl hz)),?_,?_⟩
  · intro j
    rcases mem j with h | ⟨b,hb⟩
    · exact hT h
    · exact Or.inl (hb ▸ vn b)
  · intro i
    choose idx hidx using fun b => hit i (v b) (Or.inr (mem_range_self b))
    refine ⟨Finset.univ.image idx,r,hr,ballsub.trans (convexHull_mono ?_),?_⟩
    · rintro _ ⟨b,rfl⟩
      exact ⟨idx b,Finset.mem_image_of_mem _ (Finset.mem_univ b),congrArg Prod.snd (hidx b)⟩
    · intro j hj
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
      rw [hidx b]
      exact ⟨rfl,vn b⟩
end
end ExtremalQR.Extreme
