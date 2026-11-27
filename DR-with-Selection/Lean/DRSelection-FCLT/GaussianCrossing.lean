import GaussianPrefix
open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal
noncomputable section
namespace DRSelection.Inference
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

noncomputable def weightedRemainder (b : Fin n → ℝ) (w : Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, if j ≤ (i:ℕ) then b i * w i ω else 0

omit [MeasurableSpace Ω] in
theorem prefix_add_remainder (b : Fin n → ℝ) (w : Fin n → Ω → ℝ) (j : ℕ) (ω : Ω) :
    weightedPrefix b w j ω + weightedRemainder b w j ω = ∑ i, b i * w i ω := by
  rw [weightedPrefix, weightedRemainder, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i:ℕ) < j <;> simp [h,not_le.mpr, le_of_not_gt]

theorem weightedPrefix_measurable (b : Fin n → ℝ) (w : Fin n → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (j : ℕ) : Measurable (weightedPrefix b w j) := by
  unfold weightedPrefix
  apply Finset.measurable_sum
  intro i _
  by_cases h : (i:ℕ) < j <;> simp only [h, if_false,if_true] <;> fun_prop

theorem weightedRemainder_measurable (b : Fin n → ℝ) (w : Fin n → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (j : ℕ) : Measurable (weightedRemainder b w j) := by
  unfold weightedRemainder
  apply Finset.measurable_sum
  intro i _
  by_cases h : j ≤ (i:ℕ) <;> simp only [h, if_false,if_true] <;> fun_prop

noncomputable def firstCross (b : Fin n → ℝ) (w : Fin n → Ω → ℝ) (u : ℝ) (j : ℕ) : Set Ω :=
  {ω | u ≤ weightedPrefix b w j ω ∧ ∀ l : Fin j, weightedPrefix b w l ω < u}

theorem firstCross_measurable (b : Fin n → ℝ) (w : Fin n → Ω → ℝ)
    (hw : ∀ i, Measurable (w i)) (u : ℝ) (j : ℕ) : MeasurableSet (firstCross b w u j) := by
  rw [firstCross,Set.setOf_and,Set.setOf_forall]
  exact (measurableSet_le measurable_const (weightedPrefix_measurable b w hw j)).inter
    (.iInter fun l => measurableSet_lt (weightedPrefix_measurable b w hw l) measurable_const)

private noncomputable def restrictCoords (S : Finset (Fin n)) (x : S → ℝ) (i : Fin n) : ℝ :=
  if h : i ∈ S then x ⟨i,h⟩ else 0

private theorem restrictCoords_measurable (S : Finset (Fin n)) (i : Fin n) :
    Measurable (fun x => restrictCoords S x i) := by
  unfold restrictCoords
  split <;> fun_prop

theorem firstCross_remainder_independent (Q : Measure Ω)
    (w : Fin n → Ω → ℝ) (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q)
    (b : Fin n → ℝ) (u : ℝ) (j : ℕ) :
    Q.real (firstCross b w u j ∩ {ω | 0 ≤ weightedRemainder b w j ω}) =
      Q.real (firstCross b w u j) * Q.real {ω | 0 ≤ weightedRemainder b w j ω} := by
  let S : Finset (Fin n) := Finset.univ.filter fun i => (i:ℕ)<j
  let T := Sᶜ
  let xS := fun ω (i : S) => w i ω
  let xT := fun ω (i : T) => w i ω
  let wS := fun i (z : S → ℝ) => restrictCoords S z i
  let wT := fun i (z : T → ℝ) => restrictCoords T z i
  have pre (l : ℕ) (hl : l ≤ j) (ω : Ω) :
      weightedPrefix b wS l (xS ω) = weightedPrefix b w l ω := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (i:ℕ)<l
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans_le hl⟩
      simp [h,wS,restrictCoords,hiS,xS]
    · simp [h]
  have suff (ω : Ω) : weightedRemainder b wT j (xT ω) = weightedRemainder b w j ω := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : j ≤ (i:ℕ)
    · have hiT : i ∈ T := by simpa [T,S] using h
      simp [h,wT,restrictCoords,hiT,xT]
    · simp [h]
  have eqS : xS ⁻¹' firstCross b wS u j = firstCross b w u j := by
    ext ω
    simp only [Set.mem_preimage,firstCross,Set.mem_setOf_eq,pre j le_rfl]
    have p (l : Fin j) := pre l l.isLt.le ω
    simp only [p]
  have eqT : xT ⁻¹' {z | 0 ≤ weightedRemainder b wT j z} =
      {ω | 0 ≤ weightedRemainder b w j ω} := by ext ω; change 0 ≤ weightedRemainder b wT j (xT ω) ↔ 0 ≤ weightedRemainder b w j ω; rw [suff]
  have hd := hi.indepFun_finset S T disjoint_compl_right hw
  have he := hd.measure_inter_preimage_eq_mul (firstCross b wS u j) {z | 0 ≤ weightedRemainder b wT j z}
    (firstCross_measurable b wS (restrictCoords_measurable S) u j)
    (measurableSet_le measurable_const (weightedRemainder_measurable b wT (restrictCoords_measurable T) j))
  change Q (xS ⁻¹' _ ∩ xT ⁻¹' _) = Q (xS ⁻¹' _) * Q (xT ⁻¹' _) at he
  rw [eqS,eqT] at he
  simpa only [Nat.cast_ofNat,measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal he

end DRSelection.Inference
