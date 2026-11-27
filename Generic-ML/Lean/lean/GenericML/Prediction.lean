import GenericML.SplitQuantiles

/-! Theorem 4.2 for the experiment that draws data, then a split uniformly. -/
open Finset MeasureTheory
namespace GenericML.FiniteSplits
noncomputable section

/-- Average over the uniform split at fixed data, then integrate over the data. -/
def splitProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {k : ℕ}
    (E : Ω → Fin k → Prop) : ℝ := ∫ ω, fraction (E ω) ∂μ

theorem integrable_fraction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} (E : Ω → Fin k → Prop)
    (hm : ∀ i, MeasurableSet {ω | E ω i}) : Integrable (fun ω => fraction (E ω)) μ := by
  classical
  have hi (i : Fin k) : Integrable (fun ω => if E ω i then (1:ℝ) else 0) μ := by
    have h := (integrable_const (μ := μ) (1:ℝ)).indicator (hm i)
    simpa only [Set.indicator_apply, Set.mem_setOf_eq] using h
  simpa only [fraction, average] using
    (integrable_finset_sum univ (fun i _ => hi i)).div_const (k:ℝ)

theorem fraction_union {k : ℕ} {P Q R : Fin k → Prop}
    (h : ∀ i, P i → Q i ∨ R i) : fraction P ≤ fraction Q + fraction R := by
  classical
  unfold fraction average
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  apply sum_le_sum
  intro i _
  by_cases hp : P i
  · rcases h i hp with hq | hr <;> simp [hp, *] <;> split <;> norm_num
  · simp [hp]; positivity

theorem fraction_all {k : ℕ} (hk : 0 < k) :
    fraction (fun _ : Fin k => True) = 1 := by
  simp [fraction, average, Nat.ne_of_gt hk]

/-- Finite-error version of the two tail bounds and joint coverage in Theorem 4.2.
The only distributional input is the pair of marginal single-split tail bounds.
The measurability hypotheses concern events in the probability statements. -/
theorem predictionInterval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (T L U : Ω → Fin k → ℝ)
    {β α e : ℝ} (hβ : 0 < β) (hhalf : β ≤ 1/2)
    (lo hi : Ω → ℝ)
    (hlo : lo = fun ω => quantile hk (L ω) β hβ (by linarith))
    (hhi : hi = fun ω => quantile hk (U ω) (1-β) (by linarith) (by linarith))
    (measSL : ∀ i, MeasurableSet {ω | T ω i < L ω i})
    (measSU : ∀ i, MeasurableSet {ω | U ω i < T ω i})
    (measL : ∀ i, MeasurableSet {ω | T ω i < lo ω})
    (measU : ∀ i, MeasurableSet {ω | hi ω < T ω i})
    (singleLo : splitProb μ (fun ω i => T ω i < L ω i) ≤ α/2+e)
    (singleHi : splitProb μ (fun ω i => U ω i < T ω i) ≤ α/2+e) :
    splitProb μ (fun ω i => T ω i < lo ω) ≤ β+α/2+e ∧
    splitProb μ (fun ω i => hi ω < T ω i) ≤ β+α/2+e ∧
    1-2*β-α-2*e ≤ splitProb μ (fun ω i => lo ω ≤ T ω i ∧ T ω i ≤ hi ω) := by
  classical
  have iL := integrable_fraction μ _ measL
  have iU := integrable_fraction μ _ measU
  have head {X S : Ω → Fin k → Prop} (iX : Integrable (fun ω => fraction (X ω)) μ)
      (iS : Integrable (fun ω => fraction (S ω)) μ)
      (step : ∀ ω, fraction (X ω) ≤ fraction (S ω) + β)
      (bound : splitProb μ S ≤ α/2+e) : splitProb μ X ≤ β+α/2+e := by
    have h := integral_mono iX (iS.add (integrable_const β)) step
    simp only [Pi.add_apply] at h
    rw [integral_add iS (integrable_const β)] at h
    simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
    unfold splitProb at *
    linarith
  have left := head iL (integrable_fraction μ _ measSL) (fun ω => by
    have rank := (quantileRanks hk (L ω) β hβ (by linarith)).1
    rw [← show (lo ω) = _ from congrFun hlo ω] at rank
    have h := fraction_union (P := fun i => T ω i < lo ω)
      (Q := fun i => T ω i < L ω i) (R := fun i => L ω i < lo ω)
      (by intro i h; by_cases a : T ω i < L ω i; exact Or.inl a; exact Or.inr (lt_of_le_of_lt (le_of_not_gt a) h))
    linarith) singleLo
  have right := head iU (integrable_fraction μ _ measSU) (fun ω => by
    have rank := (quantileRanks hk (U ω) (1-β) (by linarith) (by linarith)).2
    rw [← show (hi ω) = _ from congrFun hhi ω] at rank
    have h := fraction_union (P := fun i => hi ω < T ω i)
      (Q := fun i => U ω i < T ω i) (R := fun i => hi ω < U ω i)
      (by intro i h; by_cases a : U ω i < T ω i; exact Or.inl a; exact Or.inr (lt_of_lt_of_le h (le_of_not_gt a)))
    linarith) singleHi
  refine ⟨left, right, ?_⟩
  let C := fun ω (i : Fin k) => lo ω ≤ T ω i ∧ T ω i ≤ hi ω
  have iC : Integrable (fun ω => fraction (C ω)) μ := integrable_fraction μ _ (by
    intro i
    convert ((measL i).compl.inter (measU i).compl) using 1
    ext ω
    simp only [C, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt])
  have step (ω : Ω) : 1 ≤ fraction (C ω) +
      (fraction (fun i => T ω i < lo ω) + fraction (fun i => hi ω < T ω i)) := by
    let M := fun i => T ω i < lo ω ∨ hi ω < T ω i
    have a := fraction_union (P := fun _ : Fin k => True) (Q := C ω) (R := M)
      (by intro i _; by_cases h : C ω i; exact Or.inl h; right; by_cases b : T ω i < lo ω; exact Or.inl b; exact Or.inr (lt_of_not_ge (fun a => h ⟨le_of_not_gt b, a⟩)))
    have b := fraction_union (P := M) (Q := fun i => T ω i < lo ω) (R := fun i => hi ω < T ω i)
      (by intro i h; exact h)
    rw [fraction_all hk] at a
    linarith
  have h := integral_mono (integrable_const (μ := μ) (1:ℝ)) (iC.add (iL.add iU)) step
  simp only [Pi.add_apply] at h
  have hc := integral_add iC (iL.add iU)
  simp only [Pi.add_apply] at hc
  rw [hc, integral_add iL iU] at h
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  unfold splitProb at *
  change 1-2*β-α-2*e ≤ ∫ ω, fraction (C ω) ∂μ
  linarith

end
end GenericML.FiniteSplits
