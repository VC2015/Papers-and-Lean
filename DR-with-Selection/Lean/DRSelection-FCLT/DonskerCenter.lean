import DonskerUnionDelta
import GaussianConditionalContrast

/-! Centering all multipliers by their sample average leaves a product of
that average and an ordinary empirical increment. Tightness of the average
and ordinary equicontinuity suffice, even when supremum events over the
class are only outer measurable. -/
open Filter Set Finset MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.DonskerMultiplier

def weightMean {n : ℕ} (w : Fin n → ℝ) := (n:ℝ)⁻¹ * ∑ i, w i

/-- Centering the weights subtracts the mean weight times the unweighted
row sum, before taking a supremum over the index. -/
theorem centered_norm_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin n → ℝ) (x : Fin n → E) :
    ‖∑ i, (w i-weightMean w) • x i‖ / Real.sqrt n ≤
      ‖∑ i, w i • x i‖ / Real.sqrt n + |weightMean w| * (‖∑ i, x i‖ / Real.sqrt n) := by
  have he : (∑ i, (w i-weightMean w) • x i) = ∑ i, w i • x i - weightMean w • ∑ i, x i := by
    simp only [sub_smul,sum_sub_distrib,smul_sum]
  rw [he,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa [norm_smul,Real.norm_eq_abs] using norm_sub_le (∑ i, w i • x i) (weightMean w • ∑ i, x i)

private theorem gaussian_abs_integrable : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => lt_top_iff_ne_top.2 gaussianPDF_ne_top)]
  simpa only [toReal_gaussianPDF,smul_eq_mul] using DRSelection.Gaussian.integrable_pdf_mul_abs

/-- Normal marginal laws suffice for a tail bound on the mean absolute
multiplier, uniformly in the number of observations. -/
theorem gaussian_means_tight {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (law : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, (Q n).real {v | M < |weightMean (fun i => w n i v)|} < κ := by
  let c := ∫ z : ℝ, |z| ∂gaussianReal 0 1
  have hc : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(c+1)/κ,by positivity,?_⟩
  intro n
  let Y := fun v => (n:ℝ)⁻¹ * ∑ i, |w n i v|
  have hi i : Integrable (fun v => |w n i v|) (Q n) := by
    have h := gaussian_abs_integrable
    rw [← law n i] at h
    exact h.comp_measurable (mw n i)
  have intY : Integrable Y (Q n) := (integrable_finset_sum _ (fun i _ => hi i)).const_mul _
  have e (i : Fin n) : (∫ v, |w n i v| ∂Q n) = c := by
    dsimp [c]
    rw [← law n i]
    exact (integral_map (mw n i).aemeasurable (by fun_prop : Measurable (fun z : ℝ => |z|)).aestronglyMeasurable).symm
  have ey : (∫ v, Y v ∂Q n) ≤ c := by
    unfold Y
    rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
    simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hc
    · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),one_mul]
  have Mpos : 0 < (c+1)/κ := by positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all (Q n) (fun v => show 0 ≤ Y v by dsimp [Y]; positivity)) intY ((c+1)/κ)
  have le : (Q n).real {v | (c+1)/κ < |weightMean (fun i => w n i v)|} ≤
      (Q n).real {v | (c+1)/κ ≤ Y v} := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro v hv
    change (c+1)/κ < |weightMean (fun i => w n i v)| at hv
    change (c+1)/κ ≤ Y v
    apply hv.le.trans
    dsimp [Y,weightMean]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  apply le.trans_lt
  apply lt_of_mul_lt_mul_left (a := (c+1)/κ) _ Mpos.le
  apply (hmk.trans ey).trans_lt
  rw [div_mul_cancel₀ _ hκ.ne']
  linarith

variable {E O : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace O]
  {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]

/-- Convert raw multiplier net-error bounds to centered multiplier bounds
without requiring data measurability of the path norm. -/
theorem centered_conditional_net (μ : Measure O) [IsProbabilityMeasure μ]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (x : ℕ → ∀ n, Fin n → O → E)
    (tails : ∀ κ > (0:ℝ), ∃ M : ℝ, 0<M ∧ ∀ n, (Q n).real {v | M < |weightMean (fun i => w n i v)|} < κ)
    (unweighted : ∀ δ η : ℝ, 0<δ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | δ < ‖∑ i, x m n i o‖ / Real.sqrt n} < η)
    (raw : ∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | κ < (Q n).real {v | δ < ‖∑ i, w n i v • x m n i o‖ / Real.sqrt n}} < η) :
    ∀ δ κ η : ℝ, 0<δ → 0<κ → 0<η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      μ.real {o | κ < (Q n).real {v | δ <
        ‖∑ i, (w n i v-weightMean (fun j => w n j v)) • x m n i o‖ / Real.sqrt n}} < η := by
  intro δ κ η hd hk he
  obtain ⟨M,hM,tail⟩ := tails _ (half_pos hk)
  filter_upwards [unweighted (δ/2/M) (η/2) (by positivity) (half_pos he),
    raw (δ/2) (κ/2) (η/2) (half_pos hd) (half_pos hk) (half_pos he)] with m hm hr
  filter_upwards [hm,hr] with n hu hb
  let D := {o | δ/2/M < ‖∑ i, x m n i o‖ / Real.sqrt n}
  let R := fun o => {v | δ/2 < ‖∑ i, w n i v • x m n i o‖ / Real.sqrt n}
  let A := {v | M < |weightMean (fun i => w n i v)|}
  have small : μ.real (D ∪ {o | κ/2 < (Q n).real (R o)}) < η :=
    (measureReal_union_le _ _).trans_lt (by linarith [show μ.real D < η/2 from hu, show μ.real {o | κ/2 < (Q n).real (R o)} < η/2 from hb])
  apply lt_of_le_of_lt (measureReal_mono (μ:=μ) ?_) small
  intro o ho
  by_contra h
  have hd : ‖∑ i, x m n i o‖ / Real.sqrt n ≤ δ/2/M := le_of_not_gt fun c => h (Or.inl c)
  have hr : (Q n).real (R o) ≤ κ/2 := le_of_not_gt fun c => h (Or.inr c)
  have inc : {v | δ < ‖∑ i, (w n i v-weightMean (fun j => w n j v)) • x m n i o‖ / Real.sqrt n}
      ⊆ R o ∪ A := by
    intro v hv
    by_contra bad
    have hw : |weightMean (fun i => w n i v)| ≤ M := le_of_not_gt fun c => bad (Or.inr c)
    have hr : ‖∑ i, w n i v • x m n i o‖ / Real.sqrt n ≤ δ/2 := le_of_not_gt fun c => bad (Or.inl c)
    have hsmall := (le_div_iff₀ hM).mp hd
    have hprod := mul_le_mul_of_nonneg_right hw (by positivity : 0≤‖∑ i, x m n i o‖ / Real.sqrt n)
    have bound := centered_norm_le (fun i => w n i v) (fun i => x m n i o)
    exact (not_lt_of_ge (bound.trans (by linarith [hprod, hsmall, mul_comm M (‖∑ i, x m n i o‖ / Real.sqrt n)]))) hv
  have b := (measureReal_mono (μ:=Q n) inc).trans (measureReal_union_le _ _)
  exact (not_lt_of_ge (b.trans (by linarith [show (Q n).real A < κ/2 from tail n]))) ho

end DRSelection.DonskerMultiplier
