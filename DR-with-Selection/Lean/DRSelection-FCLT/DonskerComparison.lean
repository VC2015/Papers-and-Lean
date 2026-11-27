import GaussianTerminalTail
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Moments.IntegrableExpMul

/-! Fourth moments bound the weights in the finite-sum multiplier inequality.
A decreasing sequence of magnitudes contributes through the increments of the
square-root normalizations of the partial empirical sums. -/
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
namespace DRSelection.Inference

/-- Nonnegative real fourth root. -/
def fourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

theorem fourthRoot_nonneg (x : ℝ) : 0 ≤ fourthRoot x := Real.sqrt_nonneg _

theorem fourthRoot_sq (x : ℝ) : (fourthRoot x)^2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) : (fourthRoot x)^4 = x := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, fourthRoot_sq, Real.sq_sqrt hx]

theorem fourthRoot_mono : Monotone fourthRoot := fun _ _ h =>
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem fourthRoot_mul (x y : ℝ) (hx : 0 ≤ x) :
    fourthRoot (x*y) = fourthRoot x * fourthRoot y := by
  simp only [fourthRoot, Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

/-- The increase of the square root costs at most four times the increase
of the fourth root after accounting for the fourth root of the rank. -/
theorem sqrt_step_le_fourthRoot_step (i : ℕ) :
    Real.sqrt ((i:ℝ)+1) - Real.sqrt (i:ℝ) ≤
      4 * fourthRoot ((i:ℝ)+1) * (fourthRoot ((i:ℝ)+1) - fourthRoot (i:ℝ)) := by
  have h₀ := fourthRoot_nonneg (i:ℝ)
  have h₁ := fourthRoot_mono (show (i:ℝ) ≤ (i:ℝ)+1 by linarith)
  rw [← fourthRoot_sq, ← fourthRoot_sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 3*fourthRoot ((i:ℝ)+1)-fourthRoot (i:ℝ) by linarith)]

/-- Each ordered weight times the fourth root of its rank is bounded by the
sample fourth norm. Only the sum of fourth powers is needed from the weights. -/
theorem ordered_weight_le_fourth_norm (a : ℕ → ℝ) {n i : ℕ} (hi : i < n)
    (ha : ∀ j < n, 0 ≤ a j) (hdec : ∀ j < n, a (j+1) ≤ a j) :
    a i * fourthRoot ((i:ℝ)+1) ≤ fourthRoot (∑ j ∈ range n, a j ^ 4) := by
  have dec : AntitoneOn a (Set.Icc 0 n) := by
    apply antitoneOn_of_add_one_le Set.ordConnected_Icc
    intro j _ _ hj
    exact hdec j hj.2
  have portion : (∑ _j ∈ range (i+1), a i ^ 4) ≤ ∑ j ∈ range n, a j ^ 4 := by
    calc
      _ ≤ ∑ j ∈ range (i+1), a j ^ 4 := by
        apply sum_le_sum
        intro j hj
        have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact pow_le_pow_left₀ (ha i hi)
          (dec ⟨Nat.zero_le j,(hji.trans hi.le)⟩ ⟨Nat.zero_le i,hi.le⟩ hji) 4
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => by positivity)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at portion
  apply le_of_not_gt
  intro h
  have strict := pow_lt_pow_left₀ h (fourthRoot_nonneg _) (by decide : 4 ≠ 0)
  rw [fourthRoot_pow_four (sum_nonneg fun _ _ => by positivity), mul_pow,
    fourthRoot_pow_four (by positivity)] at strict
  linarith

/-- Discrete summation by parts, including the nonnegative boundary term. -/
theorem weight_drop_sum (a : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ range k, (a j - a (j+1))*Real.sqrt ((j:ℝ)+1)) =
      (∑ j ∈ range k, a j * (Real.sqrt ((j:ℝ)+1) - Real.sqrt (j:ℝ))) -
        a k * Real.sqrt (k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Prefix bound for the drops of ordered weights. At the final rank the
sequence is extended by zero, as in Abel summation. -/
theorem weight_drop_prefix_bound (a : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n)
    (ha : ∀ j ≤ n, 0 ≤ a j) (hdec : ∀ j < n, a (j+1) ≤ a j) :
    (∑ j ∈ range k, (a j - a (j+1))*Real.sqrt ((j:ℝ)+1)) ≤
      4 * fourthRoot (∑ j ∈ range n, a j ^ 4) * fourthRoot (k:ℝ) := by
  have htel (l : ℕ) : (∑ j ∈ range l, (fourthRoot ((j:ℝ)+1) - fourthRoot (j:ℝ)))
      = fourthRoot (l:ℝ) := by
    induction l with
    | zero => simp [fourthRoot]
    | succ l ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  rw [weight_drop_sum]
  calc
    _ ≤ ∑ j ∈ range k, a j * (Real.sqrt ((j:ℝ)+1) - Real.sqrt (j:ℝ)) :=
      sub_le_self _ (mul_nonneg (ha k hk) (Real.sqrt_nonneg _))
    _ ≤ ∑ j ∈ range k, (4 * fourthRoot (∑ l ∈ range n, a l ^ 4)) *
          (fourthRoot ((j:ℝ)+1) - fourthRoot (j:ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hjn := (mem_range.mp hj).trans_le hk
      have hd := fourthRoot_mono (show (j:ℝ) ≤ (j:ℝ)+1 by linarith)
      have hpoint := mul_le_mul_of_nonneg_left (sqrt_step_le_fourthRoot_step j) (ha j hjn.le)
      have hw := ordered_weight_le_fourth_norm a hjn (fun l hl => ha l hl.le) hdec
      have hprod := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hd)
      linarith
    _ = _ := by rw [← mul_sum, htel]

theorem fourthRoot_le_one_add {x : ℝ} (hx : 0 ≤ x) : fourthRoot x ≤ 1 + x := by
  by_cases h : fourthRoot x ≤ 1
  · linarith
  · have hpow := le_self_pow₀ (le_of_not_ge h) (by decide : 4 ≠ 0)
    rw [fourthRoot_pow_four hx] at hpow
    linarith

theorem fourthRoot_nat_pos {n : ℕ} (hn : 0 < n) : 0 < fourthRoot (n:ℝ) := by
  unfold fourthRoot
  positivity

/-- Normalization separates the initial-rank factor from the empirical
fourth moment, which can be bounded in expectation without independence. -/
theorem normalized_weight_drop_prefix (a : ℕ → ℝ) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (ha : ∀ j ≤ n, 0 ≤ a j) (hdec : ∀ j < n, a (j+1) ≤ a j)
    (S : ℝ) (hS : (∑ j ∈ range n, a j ^ 4) ≤ S) :
    (∑ j ∈ range k, (a j - a (j+1))*Real.sqrt ((j:ℝ)+1)) / Real.sqrt (n:ℝ) ≤
      (4 * fourthRoot (k:ℝ) / fourthRoot (n:ℝ)) * (1 + S / n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := (sum_nonneg (s:=range n) (fun i _ => (show 0 ≤ a i ^ 4 by positivity))).trans hS
  have hnroot := fourthRoot_nat_pos hn
  have hmul : fourthRoot S = fourthRoot (n:ℝ) * fourthRoot (S/n) := by
    rw [← fourthRoot_mul _ _ hn'.le]
    congr 1
    field_simp
  have hsroot := (fourthRoot_mono hS).trans (hmul.le.trans
    (mul_le_mul_of_nonneg_left (fourthRoot_le_one_add (div_nonneg hs hn'.le)) hnroot.le))
  apply (div_le_iff₀ (Real.sqrt_pos_of_pos hn')).mpr
  calc
    _ ≤ 4 * fourthRoot (∑ j ∈ range n, a j ^ 4) * fourthRoot (k:ℝ) :=
      weight_drop_prefix_bound a hk ha hdec
    _ ≤ 4 * (fourthRoot (n:ℝ) * (1+S/n)) * fourthRoot (k:ℝ) := by
      gcongr
      exact fourthRoot_nonneg _
    _ = _ := by rw [← fourthRoot_sq]; field_simp; ring

/-- Uniform expected bound for the multiplier mass up to rank k. The raw
row need only have bounded average fourth moment, so the result applies to
the positive and negative sorted parts of one Gaussian row. -/
theorem expected_normalized_weight_drop_prefix {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (a : Ω → ℕ → ℝ) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) (ha : ∀ x j, j ≤ n → 0 ≤ a x j)
    (hdec : ∀ x j, j < n → a x (j+1) ≤ a x j)
    (S : Ω → ℝ) (hS : ∀ x, (∑ j ∈ range n, a x j ^ 4) ≤ S x)
    (hi : Integrable S Q) {B : ℝ} (hm : (∫ x, S x ∂Q) ≤ n * B) :
    (∫ x, (∑ j ∈ range k, (a x j - a x (j+1))*Real.sqrt ((j:ℝ)+1)) /
      Real.sqrt (n:ℝ) ∂Q) ≤ (4 * fourthRoot (k:ℝ) / fourthRoot (n:ℝ)) * (1+B) := by
  let c := 4 * fourthRoot (k:ℝ) / fourthRoot (n:ℝ)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by norm_num) (fourthRoot_nonneg _)) (fourthRoot_nonneg _)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hmean : (∫ x, S x ∂Q) / n ≤ B := (div_le_iff₀ hn').mpr (by linarith)
  calc
    _ ≤ ∫ x, c * (1 + S x / n) ∂Q := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
        (((integrable_const 1).add (hi.div_const _)).const_mul c) ?_
      · apply div_nonneg _ (Real.sqrt_nonneg _)
        apply sum_nonneg
        intro j hj
        exact mul_nonneg (sub_nonneg.mpr (hdec x j ((mem_range.mp hj).trans_le hk))) (Real.sqrt_nonneg _)
      · exact Filter.Eventually.of_forall fun x =>
          normalized_weight_drop_prefix (a x) hn hk (ha x) (hdec x) (S x) (hS x)
    _ = c * (1 + (∫ x, S x ∂Q)/n) := by
      rw [integral_const_mul, integral_add (integrable_const 1) (hi.div_const _),
        integral_const, integral_div]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hc

theorem fourthRoot_nat_tendsto : Tendsto (fun n : ℕ => fourthRoot (n:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hnat : ∀ᶠ n : ℕ in atTop, (max 0 b)^4 ≤ (n:ℝ) :=
    (tendsto_atTop.mp tendsto_natCast_atTop_atTop) _
  filter_upwards [hnat] with n hn
  apply le_of_not_gt
  intro h
  have high : fourthRoot (n:ℝ) < max 0 b := h.trans_le (le_max_right _ _)
  have := pow_lt_pow_left₀ high (fourthRoot_nonneg _) (by decide : 4 ≠ 0)
  rw [fourthRoot_pow_four (by positivity)] at this
  linarith

/-- Every fixed initial segment vanishes after normalization by square root n. -/
theorem initial_weight_mass_bound_tendsto_zero (k : ℕ) (B : ℝ) :
    Tendsto (fun n : ℕ => (4 * fourthRoot (k:ℝ) / fourthRoot (n:ℝ)) * (1+B)) atTop (nhds 0) := by
  simpa using ((tendsto_const_nhds.div_atTop fourthRoot_nat_tendsto :
    Tendsto (fun n : ℕ => (4 * fourthRoot (k:ℝ)) / fourthRoot (n:ℝ)) atTop (nhds 0)).mul_const (1+B))

theorem gaussian_fourth_integrable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (w : Ω → ℝ) (hlaw : Q.map w = gaussianReal 0 1)
    [IsProbabilityMeasure Q] : Integrable (fun x => w x ^ 4) Q := by
  apply integrable_pow_of_mem_interior_integrableExpSet
  have h : integrableExpSet w Q = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    exact Integrable.of_integral_ne_zero ((mgf_gaussianReal hlaw t).trans_ne (Real.exp_pos _).ne')
  simp [h]

/-- Descending ranks of the positive part of a signed multiplier row. -/
def weightRank {n : ℕ} (s : ℝ) (w : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i => -(max (s * w i) 0))

/-- The ordered positive weights, extended by zero beyond the final rank. -/
def rankedWeight {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then max (s * w (weightRank s w ⟨i,hi⟩)) 0 else 0

theorem rankedWeight_nonneg {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (i : ℕ) :
    0 ≤ rankedWeight s w i := by
  unfold rankedWeight
  split <;> simp

theorem rankedWeight_decreasing {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    rankedWeight s w (i+1) ≤ rankedWeight s w i := by
  by_cases h : i+1 < n
  · have ord := Tuple.monotone_sort (fun j => -(max (s*w j) 0))
      (show (⟨i,hi⟩ : Fin n) ≤ ⟨i+1,h⟩ by exact Nat.le_succ _)
    simpa [rankedWeight,weightRank,hi,h,Function.comp] using ord
  · simpa [rankedWeight,h] using (rankedWeight_nonneg s w i)

theorem rankedWeight_fourth_sum_le {n : ℕ} (s : ℝ) (hs : |s| ≤ 1) (w : Fin n → ℝ) :
    (∑ j ∈ range n, rankedWeight s w j ^ 4) ≤ ∑ i, w i ^ 4 := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin n, (max (s*w i) 0)^4 := by
      simpa [rankedWeight] using Equiv.sum_comp (weightRank s w) (fun i => (max (s*w i) 0)^4)
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hsw : |s*w i| ≤ |w i| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right hs (abs_nonneg (w i))
      have hm : max (s*w i) 0 ≤ |w i| :=
        max_le ((le_abs_self _).trans hsw) (abs_nonneg _)
      simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (le_max_right (s*w i) 0) hm 4

/-- Uniform bound for both families of ordered drops of Gaussian weights.
Only their standard normal marginal laws are used. -/
theorem expected_gaussian_ranked_prefix {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hlaw : ∀ i, Q.map (w i) = gaussianReal 0 1) (s : ℝ) (hs : |s| ≤ 1) :
    (∫ x, (∑ j ∈ range k, (rankedWeight s (fun i => w i x) j -
       rankedWeight s (fun i => w i x) (j+1))*Real.sqrt ((j:ℝ)+1)) /
       Real.sqrt (n:ℝ) ∂Q) ≤
      (4 * fourthRoot (k:ℝ) / fourthRoot (n:ℝ)) * (1+∫ z : ℝ, z^4 ∂gaussianReal 0 1) := by
  have hi i := gaussian_fourth_integrable Q (w i) (hlaw i)
  apply expected_normalized_weight_drop_prefix Q (fun x j => rankedWeight s (fun i => w i x) j) hn hk
    (fun x j _ => rankedWeight_nonneg _ _ _) (fun x j hj => rankedWeight_decreasing _ _ j hj)
    (fun x => ∑ i, (w i x)^4) (fun x => rankedWeight_fourth_sum_le _ hs _)
    (integrable_finset_sum _ (fun i _ => hi i))
  rw [integral_finset_sum _ (fun i _ => hi i)]
  have hm (i : Fin n) : (∫ x, w i x ^ 4 ∂Q) = ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := by
    rw [← hlaw i, integral_map (hw i).aemeasurable (show AEStronglyMeasurable (fun z : ℝ => z^4) _ from (by fun_prop : Measurable (fun z : ℝ => z^4)).aestronglyMeasurable)]
  simp [hm]

end DRSelection.Inference
