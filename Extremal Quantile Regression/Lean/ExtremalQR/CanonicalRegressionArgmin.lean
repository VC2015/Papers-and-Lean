import ExtremalQR.RegressionTestDesign
import ExtremalQR.RegressionNormalization
import ExtremalQR.CutoffCriterion
open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal
namespace ExtremalQR.Extreme
noncomputable section

/-- The argmin transfer for the actual finite-sample cut hinges and the
supremum of the canonical Poisson partial sums. Only strict test points
enter the finite-dimensional law. The simplex bound is derived here. -/
theorem canonical_regression_argmin {Ω Ω' D E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace D] [CompactSpace D]
    {l : ℕ} [Nonempty (Fin l)] (P : ProbabilityMeasure Ω) (R : ProbabilityMeasure Ω')
    (X : D → E →L[ℝ] ℝ) (cont : Continuous (fun p : E × D => X p.2 p.1))
    (e : E) (intercept : ∀ d, X d e = 1) (m : E →L[ℝ] ℝ)
    (res : ℕ → Ω → ℕ → ℝ) (mark : Ω → ℕ → D) (J : Ω' → ℕ → ℝ) (M : Ω' → ℕ → D)
    (τ : Fin l → ℕ → ℝ) (k : Fin l → ℝ) (δ : ℝ)
    (x : ℕ → Ω → Fin l → E) (c : Ω' → Fin l → E)
    (mx : ∀ n, AEMeasurable (x n) P) (mc : AEMeasurable c R) :
    let S := fun n w i z => sampleValue n (res n w) (mark w) (fun d => X d z) (τ i n) δ
    let V := fun w i => Tightness.criterion m (fun t => X (M w t)) (J w) (k i)
    let B := fun w => ∑' t, hinge (J w t) (-δ)
    let Q := fun w i z => V w i z - (B w : EReal)
    (∀ᶠ n in atTop, ∀ᵐ w ∂P.toMeasure, ∀ i z, S n w i (x n w i) ≤ S n w i z) →
    (∀ᵐ w ∂ R.toMeasure, ∀ i z, z ≠ c w i → V w i (c w i) < V w i z) →
    (∀ᵐ w ∂ R.toMeasure, ∀ z, (∀ d, X d z < 0) → ∀ᶠ t in atTop, X (M w t) z ≤ J w t) →
    (∀ (t : ℕ) (v : Fin t → E) (idx : Fin t → Fin l),
      (∀ j, (∀ d, X d (v j) < 0) ∨ ∃ d, 0 < X d (v j)) →
      ∀ U : Set (Fin t → EReal), IsOpen U →
      R.toMeasure {w | (fun j => Q w (idx j) (v j)) ∈ U} ≤
        liminf (fun n => P.toMeasure {w | (fun j => (S n w (idx j) (v j) : EReal)) ∈ U}) atTop) →
    Tendsto (fun n => P.map (mx n)) atTop (𝓝 (R.map mc)) := by
  classical
  intro S V B Q opt uniq active laws
  obtain ⟨design,dense,regular,simplex⟩ := regression_test_design X cont e intercept l
  let part := fun w i s z =>
    Tightness.partialCriterion m (fun t => X (M w t)) (J w) (k i) s z - B w
  obtain ⟨N,hN⟩ := eventually_atTop.mp opt
  let S' := fun n w i z => if N ≤ n then S n w i z else 0
  apply joint_argmin_of_dense_laws P R S' part Q x c mx mc design dense
  · intro n
    by_cases hn : N ≤ n
    swap
    · exact .of_forall fun w i => by simp [S',hn,convexOn_const,convex_univ]
    simp only [S',if_pos hn]
    filter_upwards [hN n hn] with w hw
    intro i
    refine ⟨?_,hw i⟩
    let drift : E →ₗ[ℝ] ℝ := (-τ i n) • ∑ t ∈ Finset.range n, (X (mark w t)).toLinearMap
    have cv := sample_convex (Finset.range n) drift (fun t => (X (mark w t)).toLinearMap) δ (res n w)
    simpa [S,sampleValue,drift,LinearMap.sum_apply,sub_eq_add_neg,add_comm] using cv
  · filter_upwards [uniq,active] with w hu ha
    intro i
    have upper (z) (hz : ∀ d, X d z < 0) : ∃ b : ℝ, V w i z ≤ b :=
      Tightness.finite_anchor _ _ _ _ _ (ha z hz)
    have shifted (z) (H : ℝ) (h : V w i z ≤ H) : Q w i z ≤ ((H-B w : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      simpa only [sub_eq_add_neg] using add_le_add_right h (-(B w : EReal))
    obtain ⟨H,hH⟩ := upper (-e) (fun d => by simp [intercept])
    have best : V w i (c w i) ≤ V w i (-e) := by
      by_cases h : -e = c w i
      · rw [h]
      · exact (hu i _ h).le
    have bot : ⊥ < V w i (c w i) := (EReal.bot_lt_coe _).trans_le
      (le_iSup (fun s => (Tightness.partialCriterion m (fun t => X (M w t)) (J w) (k i) s (c w i) : EReal)) ∅)
    have finite := EReal.coe_toReal ((best.trans hH).trans_lt (EReal.coe_lt_top H)).ne bot.ne'
    refine ⟨fun z => shifted_partial_sup _ _,?_,?_,?_,?_,?_⟩
    · intro s
      dsimp [part,Tightness.partialCriterion]
      fun_prop
    · exact fun s => partial_criterion_convex m.toLinearMap (fun t => (X (M w t)).toLinearMap) _ _ _ s
    · refine ⟨(V w i (c w i)).toReal-B w,?_⟩
      rw [EReal.coe_sub,finite]
    · intro z hz
      simpa only [Q,sub_eq_add_neg,← EReal.coe_neg] using EReal.add_lt_add_right_coe (hu i z hz) (-B w)
    · obtain ⟨T,r,hr,hs,test⟩ := simplex i
      choose b hb using fun j : T => upper (design j).2 (test j j.2).2
      obtain ⟨C,cap⟩ := (finite_range b).exists_le
      refine ⟨T,-e,r,C-B w+1,hr,hs,?_⟩
      intro j hj
      refine ⟨(test j hj).1,?_⟩
      have bd := (hb ⟨j,hj⟩).trans (EReal.coe_le_coe_iff.mpr (cap _ (mem_range_self (⟨j,hj⟩ : T))))
      exact (shifted _ C bd).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  · intro t U op
    apply (laws t (fun j => (design j).2) (fun j => (design j).1) (fun j => regular j) U op).trans
    apply le_of_eq
    apply liminf_congr
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [S',if_pos hn]
end
end ExtremalQR.Extreme
