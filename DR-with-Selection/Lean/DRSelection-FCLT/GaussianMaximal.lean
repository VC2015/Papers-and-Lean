import GaussianCrossing
import GaussianTerminalTail

/-! The empirical threshold process runs through prefixes after sorting the
observations in a bin. The first crossing has a symmetric, independent
remainder, so at least half its mass ends on the same side of the threshold. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace DRSelection.Inference
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem gaussian_prefix_one_sided (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hN : ∀ i, Q.map (w i) = gaussianReal 0 1) (b : Fin n → ℝ) (u : ℝ) :
    Q.real {ω | ∃ j ≤ n, u ≤ weightedPrefix b w j ω} ≤
      2 * Q.real {ω | u ≤ ∑ i, b i * w i ω} := by
  classical
  let H := fun j : Fin (n+1) => firstCross b w u j
  let T := fun j : Fin (n+1) => {ω | 0 ≤ weightedRemainder b w j ω}
  let G := fun j => H j ∩ T j
  have subset_hit : {ω | ∃ j ≤ n, u ≤ weightedPrefix b w j ω} ⊆ ⋃ j, H j := by
    rintro ω ⟨j,hj,h⟩
    have ex : ∃ i, u ≤ weightedPrefix b w i ω := ⟨j,h⟩
    let i := Nat.find ex
    have hle := (Nat.find_min' ex h).trans hj
    refine mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_of_le hle⟩,Nat.find_spec ex,?_⟩
    intro l
    exact lt_of_not_ge (Nat.find_min ex l.isLt)
  have disjH : Pairwise (fun i j => Disjoint (H i) (H j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact (not_lt_of_ge h₁.1) (h₂.2 ⟨i,lt⟩)
    · exact (not_lt_of_ge h₂.1) (h₁.2 ⟨j,gt⟩)
  have mG (j : Fin (n+1)) : MeasurableSet (G j) := (firstCross_measurable b w hw u j).inter
    (measurableSet_le measurable_const (weightedRemainder_measurable b w hw j))
  have disjG : Pairwise (fun i j => Disjoint (G i) (G j)) := fun i j hij => (disjH hij).mono inter_subset_left inter_subset_left
  have terminal : (⋃ j, G j) ⊆ {ω | u ≤ ∑ i, b i * w i ω} := by
    intro ω h
    obtain ⟨j,ph,qt⟩ := mem_iUnion.mp h
    change u ≤ ∑ i, b i * w i ω
    rw [← prefix_add_remainder b w j ω]
    exact le_add_of_le_of_nonneg ph.1 qt
  have block (j : Fin (n+1)) : Q.real (H j) ≤ 2 * Q.real (G j) := by
    let c : Fin n → ℝ := fun i => if j.val ≤ i.val then b i else 0
    have hr : weightedRemainder b w j = fun ω => ∑ i, c i * w i ω := by
      funext ω
      apply Finset.sum_congr rfl
      intro i _
      by_cases hh : j.val ≤ i.val <;> simp [c,hh]
    have law : Q.map (weightedRemainder b w j) = gaussianReal 0 (projectionVariance c) := by
      rw [hr]; exact gaussian_projection Q w hw hi hN c
    have half := centered_normal_nonnegative_half Q _ (weightedRemainder_measurable b w hw j) _ law
    have mass : Q.real (G j) = Q.real (H j) * Q.real (T j) := firstCross_remainder_independent Q w hw hi b u j
    rw [mass]
    change 1 / 2 ≤ Q.real (T j) at half
    nlinarith [mul_nonneg (show 0 ≤ Q.real (H j) from measureReal_nonneg) (sub_nonneg.mpr half)]
  calc
    _ ≤ Q.real (⋃ j, H j) := measureReal_mono subset_hit
    _ = ∑ j, Q.real (H j) := measureReal_iUnion_fintype disjH (fun j => firstCross_measurable b w hw u j)
    _ ≤ ∑ j, 2 * Q.real (G j) := Finset.sum_le_sum fun j _ => block j
    _ = 2 * Q.real (⋃ j, G j) := by rw [measureReal_iUnion_fintype disjG mG,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono terminal) (by norm_num)

/-- The probability of a fluctuation of size u anywhere in a sorted bin is
bounded by the square of its conditional variance times 32/u⁴. -/
theorem gaussian_prefix_maximal (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hN : ∀ i, Q.map (w i) = gaussianReal 0 1) (b : Fin n → ℝ) {u : ℝ} (hu : 0<u) :
    Q.real {ω | ∃ j ≤ n, u ≤ |weightedPrefix b w j ω|} ≤
      32*(∑ i, b i^2)^2/u^4 := by
  let Hit := fun c : Fin n → ℝ => {ω | ∃ j ≤ n, u ≤ weightedPrefix c w j ω}
  have hup (c : Fin n → ℝ) : Q.real (Hit c) ≤ 16*(∑ i, c i^2)^2/u^4 := by
    have htail := centered_normal_tail_quartic Q _ (by fun_prop) _ (gaussian_projection Q w hw hi hN c) hu
    have hmax := gaussian_prefix_one_sided Q w hw hi hN c u
    unfold projectionVariance at htail
    apply (hmax.trans (mul_le_mul_of_nonneg_left htail (by norm_num))).trans
    change 2 * (8 * (∑ i, c i ^ 2)^2 / u^4) ≤ _
    apply le_of_eq
    ring
  have hsub : {ω | ∃ j ≤ n, u ≤ |weightedPrefix b w j ω|} ⊆ Hit b ∪ Hit (-b) := by
    rintro ω ⟨j,hj,h⟩
    rcases (le_abs.mp h) with p|q
    · exact Or.inl ⟨j,hj,p⟩
    · refine Or.inr ⟨j,hj,?_⟩
      have hn : weightedPrefix (-b) w j ω = -weightedPrefix b w j ω := by
        rw [weightedPrefix,weightedPrefix, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val<j <;> simp [hi]
      rw [hn]; linarith
  have hb := (measureReal_mono (μ := Q) hsub).trans (measureReal_union_le _ _)
  have hneg := hup (-b)
  simp only [Pi.neg_apply,neg_sq] at hneg
  exact (hb.trans (add_le_add (hup b) hneg)).trans (le_of_eq (by ring))

end DRSelection.Inference
