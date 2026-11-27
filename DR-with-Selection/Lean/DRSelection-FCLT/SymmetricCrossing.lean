import GaussianCrossing

/-! The empirical threshold process runs through prefixes after sorting the
observations in a bin. The first crossing has a symmetric, independent
remainder, so at least half its mass ends on the same side of the threshold. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace DRSelection.Inference
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem symmetric_prefix_one_sided (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (b : Fin n → ℝ) (u : ℝ)
    (half_mass : ∀ j : Fin (n+1), 1/2 ≤ Q.real {ω | 0 ≤ weightedRemainder b w j ω}) :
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
    have half := half_mass j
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

/-- The standard two-point sign law. -/
noncomputable def signLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))

theorem signLaw_map_neg : signLaw.map (fun x : ℝ => -x) = signLaw := by
  rw [signLaw, Measure.map_smul, Measure.map_add _ _ measurable_neg]
  simp [Measure.map_dirac, measurable_neg, add_comm]

theorem symmetric_sign_remainder_half (Q : Measure Ω) [IsProbabilityMeasure Q]
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (hS : ∀ i, Q.map (w i) = signLaw) (b : Fin n → ℝ) (j : ℕ) :
    1/2 ≤ Q.real {ω | 0 ≤ weightedRemainder b w j ω} := by
  let W := fun ω (i : Fin n) => w i ω
  let N := fun ω (i : Fin n) => -w i ω
  have hW : Measurable W := measurable_pi_lambda _ hw
  have hN : Measurable N := measurable_pi_lambda _ (fun i => (hw i).neg)
  have hInd := hi.comp (fun _ x => -x) (fun _ => measurable_neg)
  have sym : Q.map N = Q.map W := by
    have h₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hw i).aemeasurable)).mp hi
    have h₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hw i).neg.aemeasurable)).mp hInd
    change Q.map N = _ at h₂
    rw [h₂]
    change _ = Q.map (fun ω i => w i ω)
    rw [h₁]
    congr 1
    funext i
    change Q.map ((fun x : ℝ => -x) ∘ w i) = Q.map (w i)
    rw [← Measure.map_map measurable_neg (hw i), hS i, signLaw_map_neg]
  let f := fun x : Fin n → ℝ => weightedRemainder b (fun i y => y i) j x
  have hm : Measurable f := weightedRemainder_measurable b _ (fun i => measurable_pi_apply i) j
  have hwneg ω : f (N ω) = -(f (W ω)) := by
    simp only [f,N,W,weightedRemainder, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : j ≤ i.val <;> simp [h]
  have he : Q.real {ω | f (W ω) ≤ 0} = Q.real {ω | 0 ≤ f (W ω)} := by
    have hn' : {ω | f (W ω) ≤ 0} = N ⁻¹' (f ⁻¹' Ici 0) := by
      ext ω
      change _ ↔ 0 ≤ f (N ω)
      rw [hwneg]; simp
    rw [hn', ← map_measureReal_apply hN (hm measurableSet_Ici), sym,
      map_measureReal_apply hW (hm measurableSet_Ici)]
    rfl
  have hu : {ω | f (W ω) ≤ 0} ∪ {ω | 0 ≤ f (W ω)} = univ := by
    ext ω; simpa using le_total (f (W ω)) 0
  have hb := measureReal_union_le (μ := Q) {ω | f (W ω) ≤ 0} {ω | 0 ≤ f (W ω)}
  rw [hu, measureReal_univ_eq_one,he] at hb
  change 1/2 ≤ Q.real {ω | 0 ≤ f (W ω)}
  linarith

end DRSelection.Inference
