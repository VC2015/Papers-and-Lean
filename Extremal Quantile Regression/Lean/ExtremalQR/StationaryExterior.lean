import ExtremalQR.MixingVisits
import ExtremalQR.TypeTwoExterior
import Mathlib.MeasureTheory.Integral.Indicator

/-! In the exterior Fréchet region a positive strip contribution diverges.
Only observations below the fixed normalized cutoff can contribute a loss
relative to this strip. Their expected number stays bounded. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace ExtremalQR.Extreme
open PointProcess
noncomputable section

private theorem strip_minus_loss (δ ε u v H : ℝ) (hd : 0 ≤ δ) (hv : |v| ≤ H) :
    (if -δ ≤ u ∧ u ≤ 0 ∧ ε ≤ v then ε else 0) -
      (if u < -δ then H+δ else 0) ≤ cutHinge δ u v := by
  by_cases h : u < -δ
  · have no : ¬ (-δ ≤ u ∧ u ≤ 0 ∧ ε ≤ v) := fun e => (not_le_of_gt h) e.1
    rw [if_neg no,if_pos h,zero_sub]
    have lip := abs_max_sub_max_le_abs (v-u) (-δ-u) 0
    rw [show v-u-(-δ-u)=v+δ by ring] at lip
    exact (abs_le.mp (lip.trans ((abs_add_le _ _).trans
      (add_le_add hv (abs_of_nonneg hd).le)))).1
  · rw [if_neg h,sub_zero]
    split
    · rename_i hs
      exact cutHinge_type2_lower _ _ _ _ hs.1 hs.2.1 hs.2.2
    · unfold cutHinge hinge
      rw [max_eq_right (by linarith : -δ-u ≤ 0),sub_zero]
      exact le_max_right _ _

/-- A nonnegative loss with eventually bounded expectation cannot offset a
term that diverges almost surely. The two terms may be dependent. -/
theorem divergence_with_bounded_mean_loss {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (gain loss q : ℕ → Ω → ℝ)
    (mg : ∀ n, Measurable (gain n)) (grow : ∀ᵐ w ∂P, Tendsto (fun n => gain n w) atTop atTop)
    (nonneg : ∀ n w, 0 ≤ loss n w) (intg : ∀ n, Integrable (loss n) P)
    (C : ℝ) (mean : ∀ᶠ n in atTop, ∫ w, loss n w ∂P ≤ C)
    (d : ℝ) (lower : ∀ᶠ n in atTop, ∀ w, d + gain n w - loss n w ≤ q n w) (b : ℝ) :
    Tendsto (fun n => P.real {w | q n w ≤ b}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := (|C|+1)/(ε/2)
  have hp : 0 < ε/2 := half_pos hε
  have hM : 0 < M := div_pos (by positivity) hp
  have prod : M*(ε/2) = |C|+1 := div_mul_cancel₀ _ hp.ne'
  let B := fun n => {w | gain n w ≤ b-d+M}
  have en := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := (∅ : Set Ω)) MeasurableSet.empty (As := B)
    (fun n => measurableSet_le (mg n) measurable_const) (grow.mono (fun w h => by
      filter_upwards [h.eventually_gt_atTop (b-d+M)] with n hn
      simp [B,not_le.mpr hn]))
  have small : Tendsto (fun n => P.real (B n)) atTop (𝓝 0) := by
    simpa [measureReal_def] using
      (ENNReal.continuousAt_toReal (measure_ne_top P (∅ : Set Ω))).tendsto.comp en
  filter_upwards [small.eventually_lt_const hp,mean,lower] with n hg hm hq
  let L := {w | M ≤ loss n w}
  have mark := (mul_meas_ge_le_integral_of_nonneg (.of_forall (nonneg n)) (intg n) M).trans hm
  have prob : P.real L < ε/2 := by
    apply lt_of_mul_lt_mul_left (a := M) _ hM.le
    rw [prod]
    exact mark.trans_lt (by linarith [le_abs_self C])
  have sub : {w | q n w ≤ b} ⊆ B n ∪ L := by
    intro w hw
    change q n w ≤ b at hw
    by_cases h : M ≤ loss n w
    · exact Or.inr h
    · exact Or.inl (show gain n w ≤ b-d+M by linarith [hq w])
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono sub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans_lt
    (by linarith)

/-- At an exterior Fréchet coefficient the complete centered criterion diverges
in probability. The marginal tail estimate bounds the expected number of
observations below the cutoff. The design bound controls the linear drift. -/
theorem stationary_exterior_criterion {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) (Z : ℕ → Ω → D)
    (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (α : ℕ → ℝ) (decay : Tendsto α atTop (𝓝 0))
    (mix : ∀ k g, ∀ U, MeasurableSet[observationField Z (Iic k)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (k+g))] V →
        |P.real (U ∩ V) - P.real U * P.real V| ≤ α g)
    (u v : D → ℝ) (mu : Measurable u) (mv : Measurable v)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε)
    (mass : 0 < ν.real {x | u x ≤ 0 ∧ ε ≤ v x})
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) (nn : ∀ᶠ n in atTop, 0 ≤ a n)
    (H : ℝ) (hH : 0 ≤ H) (bound : ∀ x, |v x| ≤ H)
    (C : ℝ) (tail : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)*ν.real {x | a n*u x < -δ} ≤ C)
    (τ : ℕ → ℝ) (k : ℝ) (rank : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 k))
    (b : ℝ) :
    Tendsto (fun n => P.real {w | -τ n*(∑ i ∈ Finset.range n, v (Z i w)) +
      ∑ i ∈ Finset.range n, cutHinge δ (a n*u (Z i w)) (v (Z i w)) ≤ b})
      atTop (𝓝 0) := by
  let F := fun n => {x | a n*u x < -δ}
  let B := fun n i => Z i ⁻¹' F n
  let loss := fun n w => ∑ i ∈ Finset.range n, (B n i).indicator (fun _ => H+δ) w
  let gain := fun n w => ∑ i ∈ Finset.range n,
    if -δ ≤ a n*u (Z i w) ∧ a n*u (Z i w) ≤ 0 ∧ ε ≤ v (Z i w) then ε else 0
  have mF (n) : MeasurableSet (F n) := measurableSet_lt (mu.const_mul _) measurable_const
  have mB (n i) : MeasurableSet (B n i) := (marg i).measurable (mF n)
  have mG (n) : Measurable (gain n) := by
    apply Finset.measurable_sum
    intro i _
    have m := (mu.comp (marg i).measurable).const_mul (a n)
    exact Measurable.ite ((measurableSet_le measurable_const m).inter
      ((measurableSet_le m measurable_const).inter
      (measurableSet_le measurable_const (mv.comp (marg i).measurable)))) measurable_const measurable_const
  have il (n i) : Integrable ((B n i).indicator (fun _ => H+δ)) P :=
    (integrable_const _).indicator (mB n i)
  have mean (n) : (∫ w, loss n w ∂P) = (n:ℝ)*ν.real (F n)*(H+δ) := by
    unfold loss
    rw [integral_finset_sum _ (fun i _ => il n i)]
    have single (i) : (∫ w, (B n i).indicator (fun _ => H+δ) w ∂P) = ν.real (F n)*(H+δ) := by
      rw [integral_indicator_const _ (mB n i),smul_eq_mul]
      unfold B Measure.real
      rw [(marg i).measure_preimage (mF n).nullMeasurableSet]
    simp [single,mul_assoc]
  apply divergence_with_bounded_mean_loss P gain loss _ mG
    (stationary_exterior_strip P ν Z marg α decay mix u v mu mv hd he mass a ha nn)
    (fun n w => Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => by linarith) _)
    (fun n => integrable_finset_sum _ (fun i _ => il n i)) (C*(H+δ)) _ (-((|k|+1)*H)) _ b
  · filter_upwards [tail] with n hn
    rw [mean]
    exact mul_le_mul_of_nonneg_right hn (by linarith)
  · filter_upwards [rank.abs.eventually_lt_const (show |k| < |k|+1 by linarith)] with n hn
    intro w
    have mag : |∑ i ∈ Finset.range n, v (Z i w)| ≤ (n:ℝ)*H := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => bound (Z i w))
    have drift : |τ n*(∑ i ∈ Finset.range n, v (Z i w))| ≤ (|k|+1)*H := by
      rw [abs_mul]
      calc
        _ ≤ |τ n| *((n:ℝ)*H) := mul_le_mul_of_nonneg_left mag (abs_nonneg _)
        _ = |(n:ℝ)*τ n| *H := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn.le hH
    have hl := Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => strip_minus_loss δ ε (a n*u (Z i w)) (v (Z i w)) H hd.le (bound _))
    rw [Finset.sum_sub_distrib] at hl
    change gain n w - loss n w ≤ _ at hl
    linarith [(abs_le.mp drift).2]

end
end ExtremalQR.Extreme
