import GenericMLGaussian.VillageContrast
import GenericMLGaussian.BlockMatrices

/-! Uniform scalar studentization for a fixed nonzero contrast. On a compact
set of nondegenerate population Grams and meats, a small covariance error
and a small centering error give a small change in a tight coefficient. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace GenericML.Village
open MatrixStudentization
noncomputable section

private theorem continuous_scale {d : ℕ} (a : E d) : Continuous (scale a) := by
  have act : Continuous (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)) :=
    (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (continuous_const.inner (act.clm_apply continuous_const)).sqrt

theorem entry_norm_le_op {d : ℕ} (A : Mat d) : ‖A‖ ≤ BlockSandwich.opSize A := by
  have hn : 0 ≤ BlockSandwich.opSize A := norm_nonneg _
  exact (pi_norm_le_iff_of_nonneg hn).mpr fun i => (pi_norm_le_iff_of_nonneg hn).mpr
    fun j => BlockSandwich.entry_le_opSize A i j

/-- The factor k can be any degrees-of-freedom correction to the statistic
which converges to one. A correction applied to the standard error has the
equivalent reciprocal factor. -/
theorem uniformScalarSubstitution {d : ℕ} (a : E d) (ha : a ≠ 0) (B c L : ℝ) (hc : 0 < c)
    (e : ℝ) (he : 0 < e) :
    ∃ τ > (0:ℝ), ∀ u ∈ (conditioned d B c) ×ˢ conditioned d B c,
      ∀ y : E d, ‖y‖ ≤ L → ∀ (W : Mat d) (h k : ℝ),
      BlockSandwich.opSize (W - sandwich u) < τ → |h| < τ → |k-1| < τ →
      |k*((inner ℝ a y + h)/scale a W) - inner ℝ a y/scale a (sandwich u)| < e := by
  let K := (conditioned d B c) ×ˢ conditioned d B c
  let S := K ×ˢ Metric.closedBall (0:E d) L
  let emb := fun t : (Mat d × Mat d) × E d => (t,(sandwich t.1,((0:ℝ),(1:ℝ))))
  let f := fun t : ((Mat d × Mat d) × E d) × Mat d × ℝ × ℝ =>
    t.2.2.2 * ((inner ℝ a t.1.2 + t.2.2.1)/scale a t.2.1)
  have comp : IsCompact S :=
    ((compact_conditioned (d:=d) B c).prod (compact_conditioned B c)).prod (isCompact_closedBall _ _)
  have embC : ContinuousOn emb S := by
    intro t ht
    exact (continuousAt_id.prodMk (((sandwich_ca t.1 (posDef_of_conditioned hc ht.1.1)).comp
      continuous_fst.continuousAt).prodMk continuousAt_const)).continuousWithinAt
  have fC : ∀ t ∈ emb '' S, ContinuousWithinAt f Set.univ t := by
    rintro _ ⟨⟨u,y⟩,hut,rfl⟩
    have hs := scale_pos a ha (sandwich u) (sandwich_pd u (posDef_of_conditioned hc hut.1.1) (posDef_of_conditioned hc hut.1.2))
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · fun_prop
    · apply ContinuousAt.div
      · fun_prop
      · exact (continuous_scale a).continuousAt.comp (by fun_prop)
      · exact hs.ne'
  obtain ⟨τ,hτ,near⟩ := uniformNearWithin f _ Set.univ (comp.image_of_continuousOn embC)
    (Set.subset_univ _) fC he
  refine ⟨τ,hτ,?_⟩
  intro u hu y hy W h k hW hh hk
  have hy' : (u,y) ∈ S := ⟨hu,by simpa using hy⟩
  have distW : dist (sandwich u) W < τ := by
    rw [dist_comm,dist_eq_norm]
    exact (entry_norm_le_op _).trans_lt hW
  have near' : dist (emb (u,y)) ((u,y),(W,(h,k))) < τ := by
    simp only [emb,Prod.dist_eq,dist_self,Real.dist_eq,zero_sub,abs_neg]
    exact max_lt hτ (max_lt distW (max_lt hh (by simpa only [abs_sub_comm 1 k] using hk)))
  have h := near _ ⟨(u,y),hy',rfl⟩ _ (Set.mem_univ _) near'
  simpa [f,emb,Real.dist_eq,abs_sub_comm] using h

end
end GenericML.Village
