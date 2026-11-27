import GenericML

/-! Finite-split directional and two-sided tests, including the passage from
a strict-CDF approximation for T to a one-sided bound for −T. -/
open MeasureTheory Set Finset
namespace GenericML.MedianTests
open FiniteSplits
noncomputable section

/-- The paper's interpolated empirical median. -/
def median {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) :=
  quantile hk x (1/2) (by norm_num) (by norm_num)

theorem middle_pair {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) :
    median hk x =
      (ordered x (loRank hk (1/2) (by norm_num) (by norm_num)) +
       ordered x (hiRank hk (1/2) (by norm_num) (by norm_num))) / 2 := by
  let u : ℝ := (1/2) * (k:ℝ)
  have pos : 0 < u := mul_pos (by norm_num) (Nat.cast_pos.mpr hk)
  have bound : ⌈u⌉₊ ≤ ⌊u⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
  by_cases h : ⌊u⌋₊ = ⌈u⌉₊
  · have hp : (0:ℝ) < ⌈u⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr pos
    have w : weight k (1/2) = 1/2 := by
      change (⌊u⌋₊:ℝ) / ((⌊u⌋₊:ℝ)+(⌈u⌉₊:ℝ)) = _
      rw [h]; field_simp; ring
    unfold median quantile; rw [w]; ring
  · have le' := Nat.floor_le_ceil u
    have same : loRank hk (1/2) (by norm_num) (by norm_num) =
        hiRank hk (1/2) (by norm_num) (by norm_num) := by
      apply Fin.ext
      change ⌈u⌉₊-1 = ⌊u⌋₊
      omega
    unfold median quantile; rw [same]; ring

theorem order_map {k : ℕ} (x : Fin k → ℝ) (F : ℝ → ℝ) (mono : Monotone F) :
    ordered (F ∘ x) = F ∘ ordered x := by
  have h : (F ∘ x) ∘ Tuple.sort x = (F ∘ x) ∘ Tuple.sort (F ∘ x) :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr (mono.comp (Tuple.monotone_sort x))
  exact h.symm

theorem medianP_reject {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) {F : ℝ → ℝ}
    (mono : StrictMono F) (nonneg : ∀ x, 0 ≤ F x) (atZero : F 0=1/2)
    (convexLeft : ConvexOn ℝ (Iic 0) F) {z : ℝ} (small : F z<1/4)
    (reject : median hk (F ∘ x) < F z) : median hk x < z := by
  rw [middle_pair, order_map _ _ mono.monotone] at reject
  rw [middle_pair]
  have rank : loRank hk (1/2) (by norm_num) (by norm_num) ≤
      hiRank hk (1/2) (by norm_num) (by norm_num) := by
    let u := (1/2:ℝ)*k
    change ⌈u⌉₊-1 ≤ ⌊u⌋₊
    have he : ⌈u⌉₊ ≤ ⌊u⌋₊+1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
    omega
  exact centralMedian_lt_cutoff mono nonneg atZero convexLeft (Tuple.monotone_sort x rank) rfl small reject

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {k : ℕ}

/-- The unreflected and reflected strict tails are disjoint, including when the
statistic has an atom at the cutoff. -/
theorem oppositeTails (hk : 0 < k) (T : Ω → Fin k → ℝ)
    (meas : ∀ i, Measurable (fun ω => T ω i)) (z : ℝ) :
    splitProb μ (fun ω i => T ω i < -z) + splitProb μ (fun ω i => -T ω i < z) ≤ 1 := by
  classical
  let P := fun ω i => T ω i < -z
  let Q := fun ω i => -T ω i < z
  have iP := integrable_fraction μ P (fun i => measurableSet_lt (meas i) measurable_const)
  have iQ := integrable_fraction μ Q (fun i => measurableSet_lt (meas i).neg measurable_const)
  have h (ω : Ω) : fraction (P ω) + fraction (Q ω) ≤ 1 := by
    rw [← fraction_all hk]; unfold fraction average; rw [← add_div, ← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    apply sum_le_sum
    intro i _
    by_cases p : P ω i
    · have q : ¬ Q ω i := by change ¬ -T ω i < z; change T ω i < -z at p; linarith
      simp [p,q]
    · simp [p]; split <;> norm_num
  have H := integral_mono (iP.add iQ) (integrable_const (μ := μ) (1:ℝ)) h
  simp only [Pi.add_apply, integral_add iP iQ, integral_const, measureReal_univ_eq_one, one_smul] at H
  exact H

inductive Direction | direct | reflected

def Direction.stat (d : Direction) (T : Ω → Fin k → ℝ) : Ω → Fin k → ℝ :=
  match d with
  | .direct => T
  | .reflected => fun ω i => -T ω i

theorem Direction.measurable_stat (d : Direction) (T : Ω → Fin k → ℝ)
    (meas : ∀ i, Measurable (fun ω => T ω i)) (i : Fin k) :
    Measurable (fun ω => d.stat T ω i) := by
  cases d
  · exact meas i
  · exact (meas i).neg

def StrictCDFApprox (F : ℝ → ℝ) (T : Ω → Fin k → ℝ) (e : ℝ) : Prop :=
  ∀ z, |splitProb μ (fun ω i => T ω i < z) - F z| ≤ e

theorem signedR1 (hk : 0 < k) {F : ℝ → ℝ} (symm : ∀ x, F (-x)=1-F x)
    (T : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun ω => T ω i))
    {e : ℝ} (r1 : StrictCDFApprox μ F T e) (d : Direction) (z : ℝ) :
    splitProb μ (fun ω i => d.stat T ω i < z) ≤ F z+e := by
  cases d with
  | direct => change splitProb μ (fun ω i => T ω i < z) ≤ _; linarith [(abs_le.mp (r1 z)).2]
  | reflected =>
    have H := (abs_le.mp (r1 (-z))).1
    rw [symm z] at H
    change splitProb μ (fun ω i => -T ω i < z) ≤ _
    linarith [oppositeTails μ hk T meas z]

/-- Shape and quantile facts that will be proved for the standard normal law. -/
structure Reference (F : ℝ → ℝ) : Prop where
  strictMono : StrictMono F
  nonneg : ∀ x, 0 ≤ F x
  atZero : F 0 = 1/2
  convexLeft : ConvexOn ℝ (Iic 0) F
  reflect : ∀ x, F (-x)=1-F x
  cutoff : ∀ u, 0<u → u<1 → ∃ z, F z=u

def pMedian (hk : 0<k) (F : ℝ → ℝ) (T : Ω → Fin k → ℝ) (d : Direction) (ω : Ω) : ℝ :=
  median hk (F ∘ d.stat T ω)

def twoSided (hk : 0<k) (F : ℝ → ℝ) (T : Ω → Fin k → ℝ) (ω : Ω) : ℝ :=
  2 * min (pMedian hk F T .direct ω) (pMedian hk F T .reflected ω)

/-- R2 at the actual directional cutoff, with zero shift. -/
def ConcentrationAt (hk : 0<k) (F : ℝ → ℝ) (T : Ω → Fin k → ℝ) (u e : ℝ) : Prop :=
  ∀ (d : Direction) z, F z=u →
    μ.real {ω | median hk (d.stat T ω) < z} ≤ splitProb μ (fun ω i => d.stat T ω i < z)+e

private theorem adjustedBound (hk : 0<k) {F : ℝ → ℝ} (cdf : Reference F)
    (T : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun ω => T ω i))
    {e : ℝ} (r1 : StrictCDFApprox μ F T e) (d : Direction) {u : ℝ} (hu : 0<u) (hu' : u<1) :
    μ.real {ω | pMedian hk F T d ω < u} ≤ 2*u+2*e := by
  obtain ⟨z,hz⟩ := cdf.cutoff u hu hu'
  have eq (ω i) : F (d.stat T ω i) < u ↔ d.stat T ω i < z := hz ▸ cdf.strictMono.lt_iff_lt
  apply empiricalMedianSize μ hk (fun ω i => F (d.stat T ω i))
  · intro i
    simp only [eq]
    exact measurableSet_lt (d.measurable_stat T meas i) measurable_const
  · simp only [eq]
    simpa only [hz] using signedR1 μ hk cdf.reflect T meas r1 d z

private theorem concentratedBound (hk : 0<k) {F : ℝ → ℝ} (cdf : Reference F)
    (T : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun ω => T ω i))
    {e r u : ℝ} (r1 : StrictCDFApprox μ F T e) (r2 : ConcentrationAt μ hk F T u r)
    (d : Direction) (hu : 0<u) (hu' : u<1/4) :
    μ.real {ω | pMedian hk F T d ω < u} ≤ u+e+r := by
  obtain ⟨z,hz⟩ := cdf.cutoff u hu (by linarith)
  have inc : {ω | pMedian hk F T d ω < u} ⊆ {ω | median hk (d.stat T ω) < z} := by
    intro ω h
    exact medianP_reject hk _ cdf.strictMono cdf.nonneg cdf.atZero cdf.convexLeft
      (hz.trans_lt hu') (by rw [hz]; exact h)
  have bound := signedR1 μ hk cdf.reflect T meas r1 d z
  rw [hz] at bound
  linarith [measureReal_mono (μ := μ) inc, r2 d z hz]

/-- Theorem 4.1(i), with both signs generated from one studentized statistic.
The stated errors include every Bonferroni and median factor. -/
theorem adjustedTests (hk : 0<k) {F : ℝ → ℝ} (cdf : Reference F)
    (T : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun ω => T ω i))
    {e α : ℝ} (r1 : StrictCDFApprox μ F T e) (hα : 0<α) (hα' : α<1) :
    (∀ d, μ.real {ω | 2 * pMedian hk F T d ω < α} ≤ α+2*e) ∧
      μ.real {ω | 2 * twoSided hk F T ω < α} ≤ α+4*e := by
  constructor
  · intro d
    have sets : {ω | 2 * pMedian hk F T d ω < α} = {ω | pMedian hk F T d ω < α/2} := by
      ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
    rw [sets]
    linarith [adjustedBound μ hk cdf T meas r1 d (u := α/2) (by linarith) (by linarith)]
  · have event : {ω | 2 * twoSided hk F T ω < α} =
          {ω | pMedian hk F T .direct ω < α/4} ∪ {ω | pMedian hk F T .reflected ω < α/4} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_union, twoSided]
      rw [← min_lt_iff]; constructor <;> intro h <;> linarith
    rw [event]
    linarith [measureReal_union_le (μ := μ) {ω | pMedian hk F T .direct ω < α/4}
        {ω | pMedian hk F T .reflected ω < α/4},
      adjustedBound μ hk cdf T meas r1 .direct (u := α/4) (by linarith) (by linarith),
      adjustedBound μ hk cdf T meas r1 .reflected (u := α/4) (by linarith) (by linarith)]

/-- Theorem 4.1(ii), at the directional level u. A two-sided test at level
2u therefore invokes concentration precisely at u. -/
theorem unadjustedTests (hk : 0<k) {F : ℝ → ℝ} (cdf : Reference F)
    (T : Ω → Fin k → ℝ) (meas : ∀ i, Measurable (fun ω => T ω i))
    {e r u : ℝ} (r1 : StrictCDFApprox μ F T e) (r2 : ConcentrationAt μ hk F T u r)
    (hu : 0<u) (hu' : u<1/4) :
    (∀ d, μ.real {ω | pMedian hk F T d ω < u} ≤ u+e+r) ∧
      μ.real {ω | twoSided hk F T ω < 2*u} ≤ 2*u+2*(e+r) := by
  have h := fun d => concentratedBound μ hk cdf T meas r1 r2 d hu hu'
  refine ⟨h, ?_⟩
  have hd : μ.real {ω | pMedian hk F T .direct ω < u} ≤ u+(e+r) := by linarith [h .direct]
  have hr : μ.real {ω | pMedian hk F T .reflected ω < u} ≤ u+(e+r) := by linarith [h .reflected]
  have H := twoSidedBound μ hd hr
  change μ.real {ω | 2 * min (pMedian hk F T .direct ω) (pMedian hk F T .reflected ω) < 2*u} ≤ _
  linarith


end
end GenericML.MedianTests
