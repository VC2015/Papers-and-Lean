import GenericML.SplitQuantiles

/-! Absolute loss and interval width for the central split median. -/
open Finset MeasureTheory
namespace GenericML.FiniteSplits
noncomputable section

/-- At least half the splits have error at least as large as the median's error. -/
theorem medianAbsoluteError {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) :
    |quantile hk x (1/2) (by norm_num) (by norm_num) - t| ≤
      2 * average (fun i => |x i - t|) := by
  classical
  let q := quantile hk x (1/2) (by norm_num) (by norm_num)
  let d := |q-t|
  have ranks := quantileRanks hk x (1/2) (by norm_num) (by norm_num)
  have dpos : 0 ≤ d := abs_nonneg _
  have bound (P : Fin k → Prop) (hP : fraction P ≤ 1/2)
      (hout : ∀ i, ¬ P i → d ≤ |x i-t|) : d ≤ 2 * average (fun i => |x i-t|) := by
    have term (i : Fin k) : d ≤ d*(if P i then (1:ℝ) else 0) + |x i-t| := by
      by_cases h : P i
      · simp [h]
      · simpa [h] using hout i h
    have hsum := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => term i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_add_distrib, ← mul_sum] at hsum
    have h := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    rw [mul_comm (k:ℝ) d, mul_div_cancel_right₀ _ hk', add_div, mul_div_assoc] at h
    change d ≤ d*fraction P + average (fun i => |x i-t|) at h
    nlinarith [mul_nonneg dpos (sub_nonneg.mpr hP)]
  change d ≤ _
  by_cases ht : t ≤ q
  · apply bound (fun i => x i < q) ranks.1
    intro i hi
    change |q-t| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (sub_le_sub_right (le_of_not_gt hi) t).trans (le_abs_self _)
  · apply bound (fun i => q < x i) (by linarith [ranks.2])
    intro i hi
    change |q-t| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ht))]
    linarith [neg_le_abs (x i-t), le_of_not_gt hi]

private theorem rank_iff_card {k : ℕ} (x : Fin k → ℝ) (v : ℝ) (j : Fin k) :
    j.val < Fintype.card {i // x i ≤ v} ↔ ordered x j ≤ v := by
  have e : {i // ordered x i ≤ v} ≃ {i // x i ≤ v} :=
    (Tuple.sort x).subtypeEquiv (fun _ => Iff.rfl)
  rw [← Fintype.card_congr e]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (ordered x) v (Tuple.monotone_sort x) j

private theorem rankShift {k : ℕ} (x y : Fin k → ℝ) {b : ℝ}
    (bounded : ∀ i, x i ≤ y i+b) (j : Fin k) : ordered x j ≤ ordered y j+b := by
  let v := ordered y j
  have ord := (rank_iff_card y v j).2 (le_refl _)
  let embed (i : {i // y i ≤ v}) : {i // x i ≤ v+b} :=
    ⟨i.val, (bounded i.val).trans (add_le_add_right i.property b)⟩
  have inj : Function.Injective embed := fun i j h => Subtype.ext (congrArg (fun z : {i // x i ≤ v+b} => z.val) h)
  exact (rank_iff_card x (v+b) j).1 (ord.trans_le (Fintype.card_le_of_injective embed inj))

/-- With a common endpoint quantile, the aggregate preserves a uniform upper width bound. -/
theorem commonQuantileWidth {k : ℕ} (hk : 0 < k) (L U : Fin k → ℝ)
    (u : ℝ) (hu : 0 < u) (hu' : u < 1) {b : ℝ} (bounded : ∀ i, U i-L i ≤ b) :
    quantile hk U u hu hu' - quantile hk L u hu hu' ≤ b := by
  have rank := rankShift U L (b := b) (fun i => (sub_le_iff_le_add').1 (bounded i))
  have hw : 0 ≤ weight k u := by unfold weight; positivity
  have pos : 0 < u*(k:ℝ) := mul_pos hu (by exact_mod_cast hk)
  have hc : (0:ℝ) < ⌈u * k⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr pos
  have hw' : 0 ≤ 1-weight k u := by
    apply sub_nonneg.mpr
    unfold weight
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  unfold quantile
  linarith [mul_le_mul_of_nonneg_left (rank (loRank hk u hu hu')) hw,
    mul_le_mul_of_nonneg_left (rank (hiRank hk u hu hu')) hw']

/-- Ordered split endpoints yield a nonnegative aggregate width bounded by the same constant. -/
theorem medianIntervalWidth {k : ℕ} (hk : 0 < k) (L U : Fin k → ℝ) {b : ℝ}
    (endpoints : ∀ i, L i ≤ U i) (width : ∀ i, U i-L i ≤ b) :
    let m := fun x => quantile hk x (1/2) (by norm_num) (by norm_num)
    0 ≤ m U-m L ∧ m U-m L ≤ b := by
  have first := commonQuantileWidth hk U L (1/2) (by norm_num) (by norm_num)
    (b := 0) (fun i => sub_nonpos.mpr (endpoints i))
  exact ⟨sub_nonneg.mpr (sub_nonpos.mp first), commonQuantileWidth hk L U _ _ _ width⟩

/-- Integrating the pathwise bound gives the risk inequality for any fixed target. -/
theorem expectedMedianAbsoluteError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (hk : 0 < k) (x : Ω → Fin k → ℝ) (t : ℝ)
    (hm : Integrable (fun ω => |quantile hk (x ω) (1/2) (by norm_num) (by norm_num)-t|) μ)
    (ha : Integrable (fun ω => average (fun i => |x ω i-t|)) μ) :
    (∫ ω, |quantile hk (x ω) (1/2) (by norm_num) (by norm_num)-t| ∂μ) ≤
      2*(∫ ω, average (fun i => |x ω i-t|) ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono hm (ha.const_mul 2) (fun ω => medianAbsoluteError hk (x ω) t)

private theorem floor_three_halves : ⌊(3/2 : ℝ)⌋₊ = 1 :=
  (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
private theorem ceil_three_halves : ⌈(3/2 : ℝ)⌉₊ = 2 :=
  (Nat.ceil_eq_iff (by decide)).2 (by norm_num)
private theorem floor_one_half : ⌊(1/2 : ℝ)⌋₊ = 0 :=
  Nat.floor_eq_zero.2 (by norm_num)

/-- Three uniformly weighted split estimates give a counterexample to unit contraction. -/
theorem unitContractionCounterexample :
    ∃ x : Fin 3 → ℝ, quantile (by decide) x (1/2) (by norm_num) (by norm_num) = 1 ∧
    average (fun i => |x i - 0|) = 2/3 := by
  let x := fun (i : Fin 3) => min (i.val:ℝ) 1
  have mono : Monotone x := fun _ _ h => min_le_min_right _ (Nat.cast_le.mpr h)
  refine ⟨x, ?_, ?_⟩
  · unfold quantile
    rw [ordered_eq_self x mono]
    norm_num [weight, loRank, hiRank, x]
    norm_num [floor_three_halves, ceil_three_halves]
  · norm_num [average, Fin.sum_univ_succ, x]

/-- Three independent Bernoulli(3/4) observations, each obtained by mapping
one of four equally likely symbols to zero and the other three to one.
The median is one in 54 of 64 outcomes. One observation is one in 48. -/
theorem iidBernoulliCounterexample :
    let b := fun i : Fin 4 => if i = 0 then 0 else 1
    let Ω := (univ : Finset (Fin 4 × Fin 4 × Fin 4))
    (Ω.filter (fun z => 2 ≤ b z.1 + b z.2.1 + b z.2.2)).card = 54 ∧
    (Ω.filter (fun z => 1 ≤ b z.1)).card = 48 := by decide

/-- At beta = 1/4, two unit-width split intervals can give aggregate width 11. -/
theorem mixedWidthCounterexample :
    ∃ L U : Fin 2 → ℝ, (∀ i, U i-L i=1) ∧
      quantile (by decide) U (3/4) (by norm_num) (by norm_num) -
      quantile (by decide) L (1/4) (by norm_num) (by norm_num) = 11 := by
  let L := fun (i : Fin 2) => 10*(i.val:ℝ)
  let U := fun (i : Fin 2) => L i+1
  have hL : Monotone L := fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)
  have hU : Monotone U := fun i j h => add_le_add_right (hL h) 1
  refine ⟨L,U,fun i => by simp [U], ?_⟩
  unfold quantile
  rw [ordered_eq_self U hU, ordered_eq_self L hL]
  norm_num [weight, loRank, hiRank, U,L]
  norm_num [floor_three_halves, ceil_three_halves, floor_one_half]

end
end GenericML.FiniteSplits
