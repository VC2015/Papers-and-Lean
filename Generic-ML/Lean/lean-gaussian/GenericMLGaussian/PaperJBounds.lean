import GenericMLGaussian.BlockUniformity
import GenericMLGaussian.BlockSandwich
import GenericMLGaussian.PrimitiveBlockGaussian

/-! Only the fitted covariance needs a small mean-score drift. When the
population covariance is used, the sample meat can be omitted throughout. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.BlockPaper
open MatrixStudentization BlockSandwich
noncomputable section
universe u
variable {d : ℕ} {c C : ℝ}
local instance {j : ℕ} : Convexity.ConvexSpace ℝ (BlockScore.E j) := Convexity.ConvexSpace.ofModule

def pairFor (r : Row d c C) (b : Bool) (ω : r.Ω) : Mat d × Mat d :=
  ((r.samplePair ω).1, if b then (r.samplePair ω).2 else r.popPair.2)

theorem driftDistance (r : Row d c C) :
    dist r.popPair.2 (popMeat r.P r.U) ≤ r.driftSize := by
  rw [popMeat_eq r.P r.U (fun i => (r.uLp i).mono_exponent (by norm_num))]
  change dist (BlockScore.blockCov r.P r.U) (BlockScore.blockCov r.P r.U + BlockScore.drift r.P r.U)
      ≤ opSize (BlockScore.drift r.P r.U)
  rw [dist_eq_norm]
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun j => entry_le_opSize _ i j

theorem fittedMeatTail (r : Row d c C) {e : ℝ} (hD : r.driftSize < e/3) :
    r.P.real {ω | e ≤ dist r.popPair.2 (r.samplePair ω).2} ≤
      r.P.real {ω | e/3 ≤ dist (popMeat r.P r.U) (rawMeat r.U ω)} +
      r.P.real {ω | e/3 ≤ dist (rawMeat r.U ω) (r.samplePair ω).2} := by
  apply (measureReal_mono (μ := r.P) _).trans (measureReal_union_le _ _)
  intro ω he
  by_cases bad : e/3 ≤ dist (popMeat r.P r.U) (rawMeat r.U ω)
  · exact Or.inl bad
  · right
    by_contra hsmall
    change ¬ e/3 ≤ dist (rawMeat r.U ω) (r.samplePair ω).2 at hsmall
    have h := dist_triangle r.popPair.2 (popMeat r.P r.U) (rawMeat r.U ω)
    have h' := dist_triangle r.popPair.2 (rawMeat r.U ω) (r.samplePair ω).2
    change e ≤ dist r.popPair.2 (r.samplePair ω).2 at he
    linarith [driftDistance r, lt_of_not_ge bad, lt_of_not_ge hsmall]

theorem pairTailBound (r : Row d c C) (e : ℝ) :
    r.P.real {ω | e ≤ dist r.popPair (r.samplePair ω)} ≤
      r.P.real {ω | e ≤ dist r.popPair.1 (r.samplePair ω).1} +
      r.P.real {ω | e ≤ dist r.popPair.2 (r.samplePair ω).2} := by
  apply (measureReal_mono (μ:=r.P) _).trans (measureReal_union_le _ _)
  intro ω h
  change e ≤ dist r.popPair (r.samplePair ω) at h
  rw [Prod.dist_eq] at h
  exact le_max_iff.mp h

theorem gramOnlyTail (r : Row d c C) (e : ℝ) :
    r.P.real {ω | e ≤ dist r.popPair (pairFor r false ω)} =
      r.P.real {ω | e ≤ dist r.popPair.1 (r.samplePair ω).1} := by
  simp only [pairFor,Prod.dist_eq, Bool.false_eq_true,if_false,dist_self,
    max_eq_left dist_nonneg]

theorem pairStatistic (r : Row d c C) (b : Bool) (ω : r.Ω) :
    BlockFit.statistic b r.popPair (pairFor r b ω) r.g (r.delta ω) = r.statistic b ω := by
  cases b <;> rfl

/-- Uniformity in the population score approximation follows from the
finite-row bound and a single lower threshold on the number of blocks. -/
theorem gaussianScoreRows (hd : 0<d) (hc : 0<c) (b : Bool) (e : ℝ) (he : 0<e) :
    ∀ᶠ r in regularRows.{u} d c C b, ∀ A : Set (BlockScore.E d), MeasurableSet A →
      Convexity.IsConvexSet ℝ A →
      |r.P.real ((fun ω => BlockScore.white r.popPair.1 r.popPair.2
        (BlockScore.normalizedSum r.U ω)) ⁻¹' A) - (stdGaussian _).real A| ≤ e := by
  obtain ⟨K,hK⟩ := BlockScore.primitiveScoreGaussian.{u} d hd (C:=C) (B:=1+C) hc
  have lim : Tendsto (fun g : ℕ => K/Real.sqrt (g:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const he)
  filter_upwards [largeCount b N] with r hr
  intro A hm hconv
  have gram := popGram_conditioned r.pos r.P r.K r.iK r.gramMom
    (fun i => .of_forall fun ω => (r.gramPSD i ω).isHermitian) r.gramLower
  exact (hK r.pos r.P r.U _ r.uLp r.indepU r.zero r.scoreMom gram r.covLower A hm hconv).trans
    (hN _ hr).le

end
end GenericML.BlockPaper
