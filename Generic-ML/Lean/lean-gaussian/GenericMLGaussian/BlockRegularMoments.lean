import GenericMLGaussian.BlockUniformity
import GenericMLGaussian.BlockSandwich
import GenericMLGaussian.PrimitiveBlockGaussian

/-! Conditional-row probability bounds with constants uniform in the design.
Tightness of the coefficient follows by applying the sample normal equations
to the normalized score on well-conditioned samples. -/
open MeasureTheory ProbabilityTheory Matrix Set Finset Filter
open scoped Matrix.Norms.Elementwise
namespace GenericML.BlockPaper
open MatrixStudentization BlockSandwich
noncomputable section
universe u
variable {d : ℕ} {c C : ℝ}

theorem rowConditioned (r : Row d c C) (hC : 0≤C) :
    r.popPair ∈ (conditioned d (1+8*C) c) ×ˢ (conditioned d (1+8*C) c) := by
  refine ⟨BlockScore.conditioned_mono ?_ (by linarith : 1+C ≤ 1+8*C), ?_⟩
  · exact popGram_conditioned r.pos r.P r.K r.iK r.gramMom
      (fun i => .of_forall fun w => (r.gramPSD i w).isHermitian) r.gramLower
  · exact BlockScore.blockCov_conditioned r.P r.pos r.U r.uLp r.scoreMom r.covLower

theorem gramTail (b : Bool) (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ r in regularRows.{u} d c C b,
      r.P.real {w | e ≤ dist r.popPair.1 (r.samplePair w).1} ≤ p := by
  obtain ⟨N,bound⟩ := gram_concentrate (C:=C) d he hp
  filter_upwards [largeCount (d:=d) (c:=c) (C:=C) b N] with r hr
  exact bound r.g hr r.P r.K r.mK r.indepK r.iK r.gramMom

theorem rawTail (b : Bool) (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ r in regularRows.{u} d c C b,
      r.P.real {w | e ≤ dist (popMeat r.P r.U) (rawMeat r.U w)} ≤ p := by
  obtain ⟨N,bound⟩ := rawMeat_concentrate (C:=C) d he hp
  filter_upwards [largeCount (d:=d) (c:=c) (C:=C) b N] with r hr
  exact bound r.g hr r.P r.U r.mU (fun _ _ h => r.indepU.indepFun h)
    (fun i => (r.uLp i).integrable_norm_pow' (p:=3)) r.scoreMom

theorem scoreTight (p : ℝ) (hp : 0<p) : ∃ H > (0:ℝ), ∀ r : Row.{u} d c C,
    r.P.real {w | H ≤ ‖BlockScore.normalizedSum r.U w‖} ≤ p := by
  have decay : Tendsto (fun H : ℝ => (d:ℝ)*(1+8*C)/H^2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  obtain ⟨H,hH,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and (decay.eventually_lt_const hp)).exists
  refine ⟨H,hH,fun r => ?_⟩
  exact (BlockScore.normalizedScoreTail r.P r.pos r.U r.uLp r.indepU r.zero r.scoreMom hH).trans hh.le

theorem rootTight (b : Bool) (hc : 0<c) (hC : 0≤C) (p : ℝ) (hp : 0<p) :
    ∃ L ≥ (0:ℝ), ∀ᶠ r in regularRows.{u} d c C b,
      r.P.real {w | L < Real.sqrt r.g * ‖r.delta w‖} ≤ p := by
  have half : 0<p/2 := half_pos hp
  obtain ⟨H,hH,tight⟩ := scoreTight.{u} (d:=d) (c:=c) (C:=C) (p/2) half
  obtain ⟨L,hL,e,he,bound⟩ := BlockFit.rootFitTail (d:=d) (1+8*C) c hc
  refine ⟨L*H, (mul_pos hL hH).le, ?_⟩
  filter_upwards [gramTail.{u} (d:=d) (c:=c) (C:=C) b e (p/2) he half] with r hr
  have h := bound r.popPair.1 (rowConditioned r hC).1 r.P
    (fun w => (r.samplePair w).1) (BlockScore.normalizedSum r.U) r.delta r.g H r.fit
  have incl : {w | L*H < Real.sqrt r.g * ‖r.delta w‖} ⊆
      {w | L*H ≤ Real.sqrt r.g * ‖r.delta w‖} := by
    intro w hw
    exact (show L*H < Real.sqrt r.g * ‖r.delta w‖ from hw).le
  exact (measureReal_mono (μ:=r.P) incl).trans (h.trans ((add_le_add hr (tight r)).trans_eq (add_halves p)))

end
end GenericML.BlockPaper
