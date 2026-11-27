import GaussianTerminalTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-!
On [0,1] take every fifth dyadic level. At level m this leaves 32^m
intervals, for which a variance bound C·32⁻ᵐ and a threshold 2⁻ᵐ
make the sum of the Gaussian quartic tail bounds geometric. Independence
between the increments is unnecessary. The resulting adjacent-grid bounds
control all finer approximations of the target path.
-/

open MeasureTheory ProbabilityTheory Filter Set DRSelection.Inference
open scoped Topology NNReal ENNReal

noncomputable section

namespace DRSelection.GaussianDyadic

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def grid (m j : ℕ) : ℝ := (j : ℝ) / (32:ℝ)^m

noncomputable def increment (Z : ℝ → Ω → ℝ) (m j : ℕ) (ω : Ω) : ℝ :=
  Z (grid m (j+1)) ω - Z (grid m j) ω

noncomputable def badLevel (Z : ℝ → Ω → ℝ) (m : ℕ) : Set Ω :=
  ⋃ j : Fin (32^m), {ω | (1/2:ℝ)^m ≤ |increment Z m j ω|}

/-- No independence is required for the two-sided increment bound. -/
private theorem normal_abs_tail (Q : Measure Ω) [IsProbabilityMeasure Q] (Y : Ω → ℝ)
    (hY : Measurable Y) (v : ℝ≥0) (hN : Q.map Y = gaussianReal 0 v) {u : ℝ} (hu : 0<u) :
    Q.real {ω | u ≤ |Y ω|} ≤ 16*(v:ℝ)^2/u^4 := by
  have negLaw : Q.map (-Y) = gaussianReal 0 v := by
    change Q.map ((fun x : ℝ => -x) ∘ Y) = _
    rw [← Measure.map_map measurable_neg hY, hN]
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := v) (-1))
  have s : {ω | u ≤ |Y ω|} ⊆ {ω | u ≤ Y ω} ∪ {ω | u ≤ (-Y) ω} := by
    intro ω h
    change u ≤ |Y ω| at h
    rcases le_abs.mp h with a|b
    · exact Or.inl a
    · right
      change u ≤ -Y ω
      linarith
  have b := (measureReal_mono (μ := Q) s).trans (measureReal_union_le _ _)
  have h₁ := centered_normal_tail_quartic Q Y hY v hN hu
  have h₂ := centered_normal_tail_quartic Q (-Y) hY.neg v negLaw hu
  exact (b.trans (add_le_add h₁ h₂)).trans (le_of_eq (by ring))

/-- The probability of a large increment anywhere on level m is bounded
by 16 C² 2⁻ᵐ. The cutoff is the fifth root of the mesh width. -/
theorem level_probability_bound (Q : Measure Ω) [IsProbabilityMeasure Q] (Z : ℝ → Ω → ℝ)
    (C : ℝ) (variance : (m : ℕ) → Fin (32^m) → ℝ≥0)
    (meas : ∀ m (j : Fin (32^m)), Measurable (increment Z m j))
    (normal : ∀ m (j : Fin (32^m)), Q.map (increment Z m j) = gaussianReal 0 (variance m j))
    (rate : ∀ m j, (variance m j : ℝ) ≤ C*(1/32:ℝ)^m) (m : ℕ) :
    Q.real (badLevel Z m) ≤ 16*C^2*(1/2:ℝ)^m := by
  apply (measureReal_iUnion_fintype_le _).trans
  have h (j : Fin (32^m)) : Q.real {ω | (1/2:ℝ)^m ≤ |increment Z m j ω|} ≤
      16 * (C*(1/32:ℝ)^m)^2 / ((1/2:ℝ)^m)^4 := by
    apply (normal_abs_tail Q _ (meas m j) _ (normal m j) (pow_pos (by norm_num) m)).trans
    gcongr
    exact rate m j
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m 2, Nat.mul_comm m 4, pow_mul, pow_mul]
  have he : (32:ℝ)^m * (((1/32:ℝ)^2)^m / ((1/2:ℝ)^4)^m) = (1/2:ℝ)^m := by
    rw [← div_pow,← mul_pow]
    norm_num
  rw [← he]
  exact le_of_eq (by ring)

/-- Borel–Cantelli gives a common event of probability one on which every
sufficiently fine level obeys the adjacent-increment bound. -/
theorem ae_adjacent_bound (Q : Measure Ω) [IsProbabilityMeasure Q] (Z : ℝ → Ω → ℝ)
    (C : ℝ) (variance : (m : ℕ) → Fin (32^m) → ℝ≥0)
    (meas : ∀ m (j : Fin (32^m)), Measurable (increment Z m j))
    (normal : ∀ m (j : Fin (32^m)), Q.map (increment Z m j) = gaussianReal 0 (variance m j))
    (rate : ∀ m j, (variance m j : ℝ) ≤ C*(1/32:ℝ)^m) :
    ∀ᵐ ω ∂Q, ∀ᶠ m in atTop, ∀ j : Fin (32^m), |increment Z m j ω| ≤ (1/2:ℝ)^m := by
  have hb := level_probability_bound Q Z C variance meas normal rate
  have hs := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left (16*C^2)
  have hsum : (∑' m, Q (badLevel Z m)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ∑' m : ℕ, ENNReal.ofReal (16*C^2*(1/2:ℝ)^m)) _
    · apply ENNReal.tsum_le_tsum
      intro m
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
      exact ENNReal.ofReal_le_ofReal (hb m)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
      exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem (μ := Q) hsum] with ω hω
  filter_upwards [hω] with m hm
  intro j
  exact (lt_of_not_ge fun h => hm (mem_iUnion.mpr ⟨j,h⟩)).le

end DRSelection.GaussianDyadic
