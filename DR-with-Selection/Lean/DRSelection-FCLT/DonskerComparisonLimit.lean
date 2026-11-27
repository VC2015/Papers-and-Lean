import DonskerComparison

/-! Passing from small ordinary prefix expectations to small Gaussian
multiplier expectations uses the first ranks separately. The short prefix
vanishes as the sample grows; the remaining ranks inherit the bound on
ordinary oscillations. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
namespace DRSelection.Inference

/-- The weights on ordinary prefix means are the consecutive differences
of ranked multiplier weights multiplied by the square root of the rank. -/
def rankMass {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (j : ℕ) : ℝ :=
  (rankedWeight s w j - rankedWeight s w (j+1)) * Real.sqrt ((j:ℝ)+1)

theorem rankMass_nonneg {n : ℕ} (s : ℝ) (w : Fin n → ℝ) {j : ℕ} (hj : j < n) :
    0 ≤ rankMass s w j :=
  mul_nonneg (sub_nonneg.mpr (rankedWeight_decreasing s w j hj)) (Real.sqrt_nonneg _)

/-- Split the ordered-weight estimate after the first K ranks. -/
theorem ranked_prefix_mean_bound {n K : ℕ} (hn : 0 < n) (hK : K ≤ n)
    (s : ℝ) (hs : |s| ≤ 1) (w : Fin n → ℝ) (g : ℕ → ℝ)
    {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (head : ∀ j<K, g (j+1) ≤ B) (tail : ∀ j≥K, g (j+1) ≤ e) :
    (∑ j ∈ range n, rankMass s w j * g (j+1)) / Real.sqrt (n:ℝ) ≤
      (B * (4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) + e * 4) *
        (1 + (∑ i, w i ^ 4) / n) := by
  let p := fun j => rankMass s w j
  have hj (j : ℕ) (hj : j < n) : p j * g (j+1) ≤
      (if j < K then p j * B else 0) + p j * e := by
    by_cases h : j < K
    · rw [if_pos h]
      exact (mul_le_mul_of_nonneg_left (head j h) (rankMass_nonneg s w hj)).trans
        (le_add_of_nonneg_right (mul_nonneg (rankMass_nonneg s w hj) he))
    · rw [if_neg h, zero_add]
      exact mul_le_mul_of_nonneg_left (tail j (le_of_not_gt h)) (rankMass_nonneg s w hj)
  have hsums := sum_le_sum (fun j (hj' : j ∈ range n) => hj j (mem_range.mp hj'))
  have hflt : (range n).filter (fun j => j < K) = range K := by
    ext j
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun hj => hj.trans_le hK
  rw [sum_add_distrib, ← sum_filter, hflt, ← sum_mul, ← sum_mul] at hsums
  have normB (k : ℕ) (hk : k ≤ n) := normalized_weight_drop_prefix
    (rankedWeight s w) hn hk (fun j _ => rankedWeight_nonneg _ _ _)
    (rankedWeight_decreasing s w) _ (rankedWeight_fourth_sum_le s hs w)
  have x := normB K hK
  have y := normB n le_rfl
  change (∑ j ∈ range K, p j) / _ ≤ _ at x
  change (∑ j ∈ range n, p j) / _ ≤ _ at y
  have fr := fourthRoot_nat_pos hn
  rw [mul_div_cancel_right₀ _ fr.ne'] at y
  calc
    _ ≤ ((∑ j ∈ range K, p j) * B + (∑ j ∈ range n, p j) * e) / Real.sqrt (n:ℝ) :=
      div_le_div_of_nonneg_right hsums (Real.sqrt_nonneg _)
    _ = B * ((∑ j ∈ range K, p j)/Real.sqrt (n:ℝ)) + e * ((∑ j ∈ range n, p j)/Real.sqrt (n:ℝ)) := by ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left x hB
      have h2 := mul_le_mul_of_nonneg_left y he
      linarith

/-- The same splitting estimate in expectation, on the actual Gaussian
multipliers of the conditional bootstrap. -/
theorem gaussian_ranked_mean_bound {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {n K : ℕ} (hn : 0 < n) (hK : K ≤ n)
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i))
    (hlaw : ∀ i, Q.map (w i) = gaussianReal 0 1) (s : ℝ) (hs : |s| ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (head : ∀ j<K, g (j+1) ≤ B) (tail : ∀ j≥K, g (j+1) ≤ e) :
    (∫ v, (∑ j ∈ range n, rankMass s (fun i => w i v) j * g (j+1)) / Real.sqrt (n:ℝ) ∂Q) ≤
      (B * (4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) + e*4) *
        (1 + ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) := by
  let c := B*(4*fourthRoot (K:ℝ)/fourthRoot (n:ℝ)) + e*4
  let S := fun v => ∑ i, w i v ^ 4
  have hi i := gaussian_fourth_integrable Q (w i) (hlaw i)
  have iS : Integrable S Q := integrable_finset_sum _ (fun i _ => hi i)
  have marg (i : Fin n) : (∫ v, w i v ^ 4 ∂Q) = ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := by
    rw [← hlaw i, integral_map (hw i).aemeasurable
      (show AEStronglyMeasurable (fun z : ℝ => z^4) _ from
        (by fun_prop : Measurable (fun z : ℝ => z^4)).aestronglyMeasurable)]
  have hmean : (∫ v, S v ∂Q) = n * ∫ z : ℝ, z^4 ∂gaussianReal 0 1 := by
    dsimp [S]
    rw [integral_finset_sum _ (fun i _ => hi i)]
    simp [marg]
  calc
    _ ≤ ∫ v, c * (1 + S v / n) ∂Q := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => ?_)
        (((integrable_const 1).add (iS.div_const _)).const_mul c)
        (Filter.Eventually.of_forall fun v => ranked_prefix_mean_bound hn hK s hs _ g he hB head tail)
      exact div_nonneg (sum_nonneg fun j hj => mul_nonneg (rankMass_nonneg s _ (mem_range.mp hj)) (hg _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      rw [integral_const_mul, integral_add (integrable_const 1) (iS.div_const _),
        integral_const, integral_div,hmean]
      have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [c,hn']

end DRSelection.Inference
