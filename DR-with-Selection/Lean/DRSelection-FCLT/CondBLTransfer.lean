import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Bounded-Lipschitz transfer for the feasible multiplier bootstrap in
supplemental Theorem D.2. For each fixed data vector the expectation is taken
over the multiplier law. The outer probability on data may be evaluated on
arbitrary sets, even when a supremum over the test functions is nonmeasurable. -/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace DRSelection.Bootstrap

variable {E : Type*} [PseudoMetricSpace E]

/-- The unit bounded-Lipschitz tests for the maximum of the sup norm
and the Lipschitz constant. -/
structure BLTest (E : Type*) [PseudoMetricSpace E] where
  test : E → ℝ
  bound : ∀ x, |test x| ≤ 1
  lip : LipschitzWith 1 test

instance : Nonempty (BLTest E) := ⟨⟨fun _ => 0, fun _ => by norm_num, LipschitzWith.const' 0⟩⟩

variable {W : Type*} [MeasurableSpace W]


private theorem integrable_test {Q : Measure W} [IsProbabilityMeasure Q]
    {X : W → E} (h : BLTest E)
    (hm : AEStronglyMeasurable (fun w => h.test (X w)) Q) :
    Integrable (fun w => h.test (X w)) Q :=
  (integrable_const (1:ℝ)).mono' hm (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using h.bound (X w))

private theorem test_expectation_bound {Q : Measure W} [IsProbabilityMeasure Q]
    {X : W → E} (h : BLTest E) : |∫ w, h.test (X w) ∂Q| ≤ 1 := by
  calc
    _ ≤ ∫ w, |h.test (X w)| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ _, (1:ℝ) ∂Q := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) (ae_of_all _ fun w => h.bound (X w))
    _ = 1 := by simp

/-- For a fixed data vector, an event of conditional outer probability p
on which the distance can exceed δ contributes at most 2p. -/
theorem coupled_test_bound {Q : Measure W} [IsProbabilityMeasure Q]
    {X Y : W → E} (h : BLTest E)
    (hX : AEStronglyMeasurable (fun w => h.test (X w)) Q)
    (hY : AEStronglyMeasurable (fun w => h.test (Y w)) Q) {δ : ℝ} (hδ : 0 ≤ δ) :
    |(∫ w, h.test (X w) ∂Q) - ∫ w, h.test (Y w) ∂Q| ≤
      δ + 2 * Q.real {w | δ < dist (X w) (Y w)} := by
  let bad := {w | δ < dist (X w) (Y w)}
  let hull := toMeasurable Q bad
  have mh : MeasurableSet hull := measurableSet_toMeasurable _ _
  have hh : bad ⊆ hull := subset_toMeasurable _ _
  have p_eq : Q.real hull = Q.real bad := congrArg ENNReal.toReal (measure_toMeasurable bad)
  have bound (w : W) : |h.test (X w) - h.test (Y w)| ≤
      δ + 2 * hull.indicator (fun _ => (1:ℝ)) w := by
    by_cases hw : w ∈ hull
    · rw [indicator_of_mem hw]
      linarith [h.bound (X w),h.bound (Y w),abs_sub (h.test (X w)) (h.test (Y w))]
    · rw [indicator_of_not_mem hw,mul_zero,add_zero]
      have hdist : dist (X w) (Y w) ≤ δ := le_of_not_gt fun hw' => hw (hh hw')
      have hl := h.lip.dist_le_mul (X w) (Y w)
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using hl.trans (by simpa using hdist)
  have iind : Integrable (hull.indicator (fun _ => (1:ℝ))) Q := (integrable_const _).indicator mh
  have iX := integrable_test h hX
  have iY := integrable_test h hY
  rw [← integral_sub iX iY]
  calc
    _ ≤ ∫ w, |h.test (X w) - h.test (Y w)| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ w, δ + 2 * hull.indicator (fun _ => (1:ℝ)) w ∂Q :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        ((integrable_const _).add (iind.const_mul 2)) (ae_of_all _ bound)
    _ = _ := by rw [integral_add (integrable_const _) (iind.const_mul 2),integral_const_mul,
                       integral_indicator_const 1 mh,smul_eq_mul,mul_one,p_eq]; simp [bad]

variable [MeasurableSpace E]

/-- The supremum in the paper's definition of bootstrap consistency, with
the data held fixed. -/
noncomputable def lawGap (Q : Measure W) (X : W → E) (L : Measure E) : ℝ :=
  ⨆ h : BLTest E, |(∫ w, h.test (X w) ∂Q) - ∫ x, h.test x ∂L|

theorem test_gap_le {Q : Measure W} [IsProbabilityMeasure Q] {X : W → E}
    {L : Measure E} [IsProbabilityMeasure L] (h : BLTest E) :
    |(∫ w, h.test (X w) ∂Q) - ∫ x, h.test x ∂L| ≤ lawGap Q X L := by
  apply le_ciSup _ h
  refine ⟨2,?_⟩
  rintro d ⟨g,rfl⟩
  calc
    _ ≤ |∫ w, g.test (X w) ∂Q| + |∫ x, g.test x ∂L| := abs_sub _ _
    _ ≤ _ := by linarith [test_expectation_bound (Q := Q) (X := X) g,
                            show |∫ x, g.test x ∂L| ≤ 1 from test_expectation_bound (Q := L) (X := id) g]

theorem lawGap_le_of_coupled {Q : Measure W} [IsProbabilityMeasure Q] {X Y : W → E}
    (hX : ∀ h : BLTest E, AEStronglyMeasurable (fun w => h.test (X w)) Q)
    (hY : ∀ h : BLTest E, AEStronglyMeasurable (fun w => h.test (Y w)) Q)
    (L : Measure E) [IsProbabilityMeasure L] {δ : ℝ} (hδ : 0 ≤ δ) :
    lawGap Q X L ≤ lawGap Q Y L + δ + 2 * Q.real {w | δ < dist (X w) (Y w)} := by
  apply ciSup_le
  intro h
  have h1 := coupled_test_bound h (hX h) (hY h) hδ
  have h2 := test_gap_le (Q := Q) (X := Y) (L := L) h
  linarith [abs_sub_le (∫ w, h.test (X w) ∂Q) (∫ w, h.test (Y w) ∂Q) (∫ x, h.test x ∂L)]

/-- Vanishing upper tails in outer probability allow the data and multiplier
spaces to vary with sample size. No measurability of the tail set is required. -/
noncomputable def VanishesInOuterProbability {D : ℕ → Type*} [∀ n, MeasurableSpace (D n)]
    (P : (n : ℕ) → Measure (D n)) (a : (n : ℕ) → D n → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun n => (P n).real {d | ε < a n d}) atTop (𝓝 0)

/-- A negligible feasible-to-oracle discrepancy in multiplier probability,
itself in outer data probability, preserves the oracle's conditional law.
The two assumptions correspond to the leading process and final remainder
in the proof of Theorem D.2. -/
theorem conditional_law_transfer
    {D V : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (V n)]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (L : Measure E) [IsProbabilityMeasure L] (X Y : (n : ℕ) → D n → V n → E)
    (hX : ∀ n d (h : BLTest E), AEStronglyMeasurable (fun v => h.test (X n d v)) (Q n))
    (hY : ∀ n d (h : BLTest E), AEStronglyMeasurable (fun v => h.test (Y n d v)) (Q n))
    (oracle : VanishesInOuterProbability P (fun n d => lawGap (Q n) (Y n d) L))
    (remainder : ∀ δ > 0, VanishesInOuterProbability P
      (fun n d => (Q n).real {v | δ < dist (X n d v) (Y n d v)})) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (X n d) L) := by
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let η := ε / 6
  have hη : 0 < η := div_pos hε (by norm_num)
  let a (n : ℕ) (d : D n) := lawGap (Q n) (Y n d) L
  let b (n : ℕ) (d : D n) := (Q n).real {v | δ < dist (X n d v) (Y n d v)}
  have eventBound (n : ℕ) : {d | ε < lawGap (Q n) (X n d) L} ⊆
      {d | δ < a n d} ∪ {d | η < b n d} := by
    intro d hd
    by_contra notmem
    have ha : a n d ≤ δ := le_of_not_gt fun h => notmem (Or.inl h)
    have hb : b n d ≤ η := le_of_not_gt fun h => notmem (Or.inr h)
    have h := lawGap_le_of_coupled (hX n d) (hY n d) L hδ.le
    change lawGap (Q n) (X n d) L ≤ a n d + δ + 2 * b n d at h
    change ε < lawGap (Q n) (X n d) L at hd
    dsimp only [δ,η] at *
    linarith
  have limA := oracle δ hδ
  have limB := remainder δ hδ η hη
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (P n).real {d | δ < a n d} + (P n).real {d | η < b n d}) atTop (𝓝 0)
      from by simpa only [add_zero] using limA.add limB)
  · exact fun _ => measureReal_nonneg
  · intro n
    exact (measureReal_mono (μ := P n) (eventBound n)).trans (measureReal_union_le _ _)

end DRSelection.Bootstrap
