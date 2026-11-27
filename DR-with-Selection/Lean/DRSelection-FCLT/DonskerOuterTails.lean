import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Extended-valued measurable covers also handle classes without a common
envelope. A dyadic outer tail estimate gives an integrable, real-valued
majorant almost everywhere. The cover is independent of the scale used in
the tail estimate. -/
open Set Filter MeasureTheory Finset
open scoped Topology ENNReal
noncomputable section
namespace DRSelection.DonskerMultiplier
variable {Ω : Type*} [MeasurableSpace Ω]

def upperLevels (μ : Measure Ω) (X : Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  ⨆ q : ℚ, (toMeasurable μ {z | (q:ℝ) < X z}).indicator (fun _ => ENNReal.ofReal (q:ℝ)) x

theorem measurable_upperLevels (μ : Measure Ω) (X : Ω → ℝ) : Measurable (upperLevels μ X) :=
  Measurable.iSup fun _ => measurable_const.indicator (measurableSet_toMeasurable ..)

theorem le_upperLevels (μ : Measure Ω) (X : Ω → ℝ) (x : Ω) :
    ENNReal.ofReal (X x) ≤ upperLevels μ X x := by
  by_contra! h
  have fin := h.trans_le (le_top : ENNReal.ofReal (X x) ≤ ⊤)
  have hx : (upperLevels μ X x).toReal < X x := (ENNReal.lt_ofReal_iff_toReal_lt fin.ne).mp h
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn hx
  have inner : x ∈ toMeasurable μ {z | (q:ℝ) < X z} := subset_toMeasurable μ _ hi
  have le := le_iSup (fun q : ℚ => (toMeasurable μ {z | (q:ℝ) < X z}).indicator (fun _ => ENNReal.ofReal (q:ℝ)) x) q
  rw [indicator_of_mem inner] at le
  exact (not_le_of_gt ((ENNReal.lt_ofReal_iff_toReal_lt fin.ne).mpr lo)) le

theorem upperLevels_tail (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    μ {x | ENNReal.ofReal t < upperLevels μ X x} ≤ μ {x | t < X x} := by
  classical
  let A := {x | t < X x}
  let H := toMeasurable μ A
  have hq (q : ℚ) : ∀ᵐ x ∂μ, t < (q:ℝ) → x ∈ toMeasurable μ {z | (q:ℝ)<X z} → x ∈ H := by
    by_cases h : t < (q:ℝ)
    · have empty : {z | (q:ℝ)<X z} ∩ Hᶜ = ∅ :=
        eq_empty_iff_forall_not_mem.mpr fun z hz => hz.2 (subset_toMeasurable μ A (h.trans hz.1))
      rw [ae_iff]
      have setEq : {x | ¬ (t < (q:ℝ) → x ∈ toMeasurable μ {z | (q:ℝ)<X z} → x ∈ H)} =
          toMeasurable μ {z | (q:ℝ)<X z} ∩ Hᶜ := by ext; simp [h]
      rw [setEq,Measure.measure_toMeasurable_inter (measurableSet_toMeasurable μ A).compl (measure_ne_top μ _),empty,measure_empty]
    · exact ae_of_all _ fun _ htq => False.elim (h htq)
  calc
    μ {x | ENNReal.ofReal t < upperLevels μ X x} ≤ μ H := by
      apply measure_mono_ae
      filter_upwards [ae_all_iff.mpr hq] with x hh hx
      change x ∈ H
      by_contra hneg
      apply (not_le_of_gt hx)
      apply iSup_le
      intro q
      by_cases inner : x ∈ toMeasurable μ {z | (q:ℝ)<X z}
      · rw [indicator_of_mem inner]
        exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun hi => hneg (hh q hi inner))
      · rw [indicator_of_not_mem inner]
        exact zero_le _
    _ = _ := measure_toMeasurable A

/-- The real cover sets any infinite values to zero. The dyadic bound below
ensures that those values form a null set. -/
def tailCover (μ : Measure Ω) (X : Ω → ℝ) (x : Ω) : ℝ := (upperLevels μ X x).toReal

/-- A geometric sum over dyadic levels bounds the first moment by three
times the starting level when the tail drops by a factor of four. -/
theorem dyadic_majorant (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (T : ℝ) (hT : 0<T)
    (tails : ∀ j : ℕ, μ.real {x | T*(2:ℝ)^j < X x} ≤ (1/4:ℝ)^j) :
    Measurable (tailCover μ X) ∧ Integrable (tailCover μ X) μ ∧
    (∀ᵐ x ∂μ, X x ≤ tailCover μ X x) ∧ (∫ x, tailCover μ X x ∂μ) ≤ 3*T := by
  classical
  let U := upperLevels μ X
  have mU := measurable_upperLevels μ X
  let l := fun j : ℕ => T*(2:ℝ)^j
  let a := fun j => ENNReal.ofReal (l j)
  let Y := fun j x => min (U x) (a j)
  have hl (j : ℕ) : 0 ≤ l j := by dsimp [l]; positivity
  have ma (j : ℕ) : Measurable (Y j) := mU.min measurable_const
  have hm : Monotone a := fun i j hij => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hT.le)
  have mY : Monotone Y := fun i j hij x => min_le_min_left _ (hm hij)
  have hmass (j : ℕ) : μ {x | a j < U x} ≤ ENNReal.ofReal ((1/4:ℝ)^j) :=
    (upperLevels_tail μ X (hl j)).trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr (tails j))
  have rec (j : ℕ) : (∫⁻ x, Y (j+1) x ∂μ) ≤ (∫⁻ x, Y j x ∂μ) + ENNReal.ofReal (T*(1/2:ℝ)^j) := by
    let A := {x | a j < U x}
    have mA : MeasurableSet A := measurableSet_lt measurable_const mU
    have hdbl : a (j+1) = a j + a j := by
      change ENNReal.ofReal (l (j+1)) = _
      rw [← ENNReal.ofReal_add (hl j) (hl j)]
      congr 1
      dsimp [l]
      rw [pow_succ]
      ring
    calc
      (∫⁻ x, Y (j+1) x ∂μ) ≤ ∫⁻ x, Y j x + A.indicator (fun _ => a j) x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases h : x ∈ A
        · have ltj : a j < U x := h
          simpa only [indicator_of_mem h,Y,min_eq_right ltj.le,←hdbl] using min_le_right (U x) (a (j+1))
        · have le : U x ≤ a j := le_of_not_gt h
          simp only [indicator_of_not_mem h,Y,min_eq_left le,add_zero]
          exact min_le_left .. 
      _ = (∫⁻ x, Y j x ∂μ) + a j * μ A := by
        rw [lintegral_add_left (ma j),lintegral_indicator_const mA]
      _ ≤ _ := by
        apply add_le_add_left
        calc
          a j * μ A ≤ a j * ENNReal.ofReal ((1/4:ℝ)^j) := mul_le_mul_left' (hmass j) _
          _ = _ := by
            rw [← ENNReal.ofReal_mul (hl j)]
            congr 1
            dsimp [l]
            rw [mul_assoc,← mul_pow]
            norm_num
  have hpart (j : ℕ) : (∫⁻ x, Y j x ∂μ) ≤ ENNReal.ofReal (T*(3-2*(1/2:ℝ)^j)) := by
    induction j with
    | zero =>
      simpa [Y,a,l,show (3:ℝ)-2=1 by norm_num] using (lintegral_mono (μ:=μ) (fun x => min_le_right (U x) (a 0)))
    | succ j ih =>
      have hsmall : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hn : 0 ≤ T*(3-2*(1/2:ℝ)^j) := mul_nonneg hT.le (by linarith)
      apply (rec j).trans
      apply (add_le_add_right ih _).trans
      rw [← ENNReal.ofReal_add hn (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_succ]
      ring_nf
      rfl
  have inf : Tendsto a atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hT)
  have limits (x : Ω) : (⨆ j, Y j x) = U x := by
    apply le_antisymm (iSup_le fun j => min_le_left ..)
    have h := (tendsto_const_nhds (x:=U x)).min inf
    rw [min_eq_left le_top] at h
    exact le_of_tendsto h (Eventually.of_forall fun j => le_iSup (fun i => Y i x) j)
  have hmean : (∫⁻ x, U x ∂μ) ≤ ENNReal.ofReal (3*T) := by
    calc
      (∫⁻ x, U x ∂μ) = ∫⁻ x, ⨆ j, Y j x ∂μ := by simp only [limits]
      _ = _ := lintegral_iSup ma mY
      _ ≤ _ := iSup_le fun j => (hpart j).trans (ENNReal.ofReal_le_ofReal (by
        nlinarith [mul_nonneg hT.le (show 0 ≤ (1/2:ℝ)^j by positivity)]))
  have finite := lt_of_le_of_lt hmean ENNReal.ofReal_lt_top
  have ae := ae_lt_top mU finite.ne
  refine ⟨mU.ennreal_toReal,integrable_toReal_of_lintegral_ne_top mU.aemeasurable finite.ne,?_,?_⟩
  · filter_upwards [ae] with x hx
    have le := ENNReal.toReal_mono hx.ne (le_upperLevels μ X x)
    rw [ENNReal.toReal_ofReal'] at le
    exact (le_max_left (X x) 0).trans le
  · change (∫ x, (U x).toReal ∂μ) ≤ _
    rw [integral_toReal mU.aemeasurable ae]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmean

end DRSelection.DonskerMultiplier
