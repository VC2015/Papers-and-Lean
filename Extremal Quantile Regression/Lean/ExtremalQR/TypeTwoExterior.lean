import ExtremalQR.BoundaryRecovery

/-! Outside the Fréchet domain the fitted value is positive on a region
of positive probability. Since the type 2 multiplier tends to zero, a
bounded score of positive mean eventually bounds each empirical hinge
from below. The resulting sum diverges without a moment assumption on
the unscaled response. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace ExtremalQR.Extreme
noncomputable section

theorem type2_limit_exterior {E : Type*} (m : E → ℝ) (x : ℕ → E → ℝ) (J : ℕ → ℝ)
    (k : ℝ) (z : E) (hJ : ∀ i, J i ≤ 0) (ε : ℝ) (hε : 0 < ε)
    (visits : Set.Infinite {i | ε ≤ x i z}) :
    Tightness.criterion m x J k z = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt ((b + k*m z)/ε)
  obtain ⟨s,hs,hcard⟩ := visits.exists_subset_card_eq N
  have bound : (N:ℝ)*ε ≤ ∑ i ∈ s, max (x i z - J i) 0 := by
    calc
      _ = ∑ _i ∈ s, ε := by simp [hcard]
      _ ≤ _ := Finset.sum_le_sum fun i hi => (show ε ≤ x i z - J i by
        have h : ε ≤ x i z := hs hi
        linarith [hJ i]).trans (le_max_left _ _)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (show b < Tightness.partialCriterion m x J k s z by
    unfold Tightness.partialCriterion
    linarith [(div_lt_iff₀ hε).mp hN])) (le_iSup (fun t => (Tightness.partialCriterion m x J k t z : EReal)) s)

private def lowerScore (δ H t u v : ℝ) : ℝ :=
  max (-(H+δ)) (max v 0 - 2*t*|u|)

private theorem lowerScore_bound {δ H t u v : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hv : |v| ≤ H) :
    |lowerScore δ H t u v| ≤ H+δ := by
  have hH := (abs_nonneg v).trans hv
  rw [abs_le]
  refine ⟨le_max_left _ _,max_le (by linarith) ?_⟩
  have hb : max v 0 ≤ H := max_le ((le_abs_self _).trans hv) hH
  nlinarith [mul_nonneg ht (abs_nonneg u)]

private theorem lowerScore_le_cut {δ H t a u v : ℝ} (hδ : 0 ≤ δ) (ha : |a| ≤ t) (hv : |v| ≤ H) :
    lowerScore δ H t u v ≤ cutHinge δ (a*u) v := by
  have bound := abs_max_sub_max_le_abs (v-a*u) (-δ-a*u) 0
  have first := abs_max_sub_max_le_abs (v-a*u) v 0
  have second := abs_max_sub_max_le_abs (-δ-a*u) (-δ) 0
  rw [show (v-a*u)-(-δ-a*u) = v+δ by ring] at bound
  have top := (abs_add_le v δ).trans (add_le_add hv (abs_of_nonneg hδ).le)
  have mδ : max (-δ) 0 = 0 := max_eq_right (by linarith)
  rw [mδ,sub_zero,show -δ-a*u - -δ = -(a*u) by ring,abs_neg] at second
  rw [show v-a*u-v = -(a*u) by ring,abs_neg] at first
  have ham : |a*u| ≤ t*|u| := (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  apply max_le
  · exact (abs_le.mp (bound.trans top)).1
  · unfold cutHinge hinge
    linarith [(abs_le.mp first).1,(abs_le.mp second).2]

/-- Under the bounded-observable strong law, the centered empirical
criterion diverges at any exterior coefficient. The drift can be any
sequence eventually bounded below. -/
theorem type2_empirical_exterior {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → D) (u v : D → ℝ) (mu : Measurable u) (mv : Measurable v)
    (H δ : ℝ) (hv : ∀ x, |v x| ≤ H) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (outside : 0 < ν {x | 0 < v x})
    (lln : ∀ (f : D → ℝ), Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      ∀ᵐ w ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (Z i w)) / n) atTop (𝓝 (∫ x, f x ∂ν)))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (drift : ℕ → Ω → ℝ)
    (hd : ∀ᵐ w ∂P, ∃ C : ℝ, ∀ᶠ n in atTop, C ≤ drift n w) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => drift n w +
      ∑ i ∈ Finset.range n, cutHinge δ (a n*u (Z i w)) (v (Z i w))) atTop atTop := by
  let t := fun j : ℕ => ((j:ℝ)+1)⁻¹
  have ht (j) : 0 < t j := inv_pos.mpr (by positivity)
  have h0 : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let f := fun j x => lowerScore δ H (t j) (u x) (v x)
  have mf (j) : Measurable (f j) := by
    unfold f lowerScore
    fun_prop
  have bf (j x) : |f j x| ≤ H+δ := lowerScore_bound hδ (ht j).le (hv x)
  have pos : 0 < ∫ x, max (v x) 0 ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (f := fun x => max (v x) 0) (fun x => le_max_right _ _) _).2
    · have eq : Function.support (fun x => max (v x) 0) = {x | 0 < v x} := by
        ext x
        simp only [Function.mem_support,mem_setOf_eq]
        rcases le_or_gt (v x) 0 with h | h
        · simp [max_eq_right h,not_lt_of_ge h]
        · simp [max_eq_left h.le,h.ne',h]
      rwa [eq]
    · apply (integrable_const H).mono' (mv.max measurable_const).aestronglyMeasurable
      exact .of_forall fun x => by
        change ‖max (v x) (0:ℝ)‖ ≤ H
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (hv x)) hH
  have means : Tendsto (fun j => ∫ x, f j x ∂ν) atTop (𝓝 (∫ x, max (v x) 0 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => H+δ)
      (fun j => (mf j).aestronglyMeasurable) (integrable_const _)
      (fun j => .of_forall fun x => bf j x)
    apply Filter.Eventually.of_forall
    intro x
    have lim := tendsto_const_nhds (x := -(H+δ)) |>.max
      ((tendsto_const_nhds (x := max (v x) 0)).sub ((h0.const_mul 2).mul_const |u x|))
    simpa only [f,lowerScore,mul_zero,zero_mul,sub_zero,max_eq_right (show -(H+δ) ≤ max (v x) 0 by linarith [le_max_right (v x) 0])] using lim
  obtain ⟨j,hj⟩ := (means.eventually_const_lt pos).exists
  filter_upwards [lln (f j) (mf j) ⟨H+δ,bf j⟩,hd] with w hw hdw
  obtain ⟨C,hC⟩ := hdw
  have growth := hw.pos_mul_atTop hj tendsto_natCast_atTop_atTop
  have grows : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, f j (Z i w)) atTop atTop := by
    apply growth.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  apply tendsto_atTop_mono' _ _ (tendsto_atTop_add_const_left _ C grows)
  filter_upwards [hC,Metric.tendsto_nhds.mp ha _ (ht j)] with n hn hs
  apply add_le_add hn
  apply Finset.sum_le_sum
  intro i _
  exact lowerScore_le_cut hδ (le_of_lt (by simpa only [Real.dist_eq,sub_zero] using hs)) (hv _)

/-- Independent observations supply the bounded-observable strong law
in the exterior calculation. The response may have infinite moments. -/
theorem type2_iid_exterior {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → D) (hZ : ∀ i, MeasurePreserving (Z i) P ν) (ind : iIndepFun Z P)
    (u v : D → ℝ) (mu : Measurable u) (mv : Measurable v) (H δ : ℝ)
    (hv : ∀ x, |v x| ≤ H) (hH : 0 ≤ H) (hδ : 0 ≤ δ) (outside : 0 < ν {x | 0 < v x})
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (drift : ℕ → Ω → ℝ)
    (hd : ∀ᵐ w ∂P, ∃ C : ℝ, ∀ᶠ n in atTop, C ≤ drift n w) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => drift n w +
      ∑ i ∈ Finset.range n, cutHinge δ (a n*u (Z i w)) (v (Z i w))) atTop atTop := by
  apply type2_empirical_exterior P ν Z u v mu mv H δ hv hH hδ outside _ a ha drift hd
  rintro f mf ⟨B,hb⟩
  have obs (i) : IdentDistrib (Z i) (Z 0) P P :=
    ⟨(hZ i).measurable.aemeasurable,(hZ 0).measurable.aemeasurable,(hZ i).map_eq.trans (hZ 0).map_eq.symm⟩
  have I : Integrable (f ∘ Z 0) P := (integrable_const B).mono'
    (mf.comp (hZ 0).measurable).aestronglyMeasurable (.of_forall fun w => hb _)
  have ll := strong_law_ae_real (fun i => f ∘ Z i) I
    (fun i j ne => (ind.comp (fun _ => f) (fun _ => mf)).indepFun ne)
    (fun i => (obs i).comp mf)
  have mean : (∫ w, f (Z 0 w) ∂P) = ∫ x, f x ∂ν := by
    rw [← (hZ 0).map_eq,integral_map (hZ 0).measurable.aemeasurable mf.aestronglyMeasurable]
  simpa only [Function.comp_apply,mean] using ll

/-- On the design support, a coefficient outside the closed Fréchet
domain has a positive fitted value throughout a region of positive
mark probability. The marked arrival criterion is therefore infinite. -/
theorem type2_canonical_exterior {Ω D E : Type*} [MeasurableSpace Ω] [TopologicalSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure D) [IsProbabilityMeasure ν] [Measure.IsOpenPosMeasure ν]
    (X : ℕ → Ω → D) (hX : ∀ i, MeasurePreserving (X i) P ν) (ind : iIndepFun X P)
    (v : D → E → ℝ) (m : E → ℝ) (k : ℝ) (z : E) (cv : Continuous (fun x => v x z))
    (outside : ∃ x, 0 < v x z) (ξ : ℝ) (Γ : ℕ → Ω → ℝ) (hn : ∀ᵐ w ∂P, ∀ i, 0 ≤ Γ i w)
    (scale : D → ℝ) (hs : ∀ x, 0 ≤ scale x) :
    ∀ᵐ w ∂P, Tightness.criterion m (fun i => v (X i w))
      (fun i => -(Γ i w ^ (-ξ))*scale (X i w)) k z = ⊤ := by
  obtain ⟨d,hd⟩ := outside
  let ε := v d z / 2
  let B := {x | ε < v x z}
  have hε : 0 < ε := by dsimp [ε]; linarith
  have op : IsOpen B := isOpen_lt continuous_const cv
  have prob : 0 < ν B := op.measure_pos ν ⟨d,by change v d z / 2 < v d z; linarith⟩
  have hit := Tightness.ae_region_visits X (fun _ : Unit => B) (fun i => (hX i).measurable)
    (fun _ => op.measurableSet) ind (fun _ => ν B) (fun _ => prob.ne')
    (fun _ i => (hX i).measure_preimage op.measurableSet.nullMeasurableSet)
  filter_upwards [hit,hn] with w hw hΓ
  refine type2_limit_exterior m _ _ k z ?_ ε hε ?_
  · intro i
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg (hΓ i) _)) (hs _)
  · apply (hw ()).mono
    intro i hi
    exact le_of_lt (show ε < v (X i w) z from hi)

end
end ExtremalQR.Extreme
