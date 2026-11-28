import ExtremalQR.PointProcess
import Mathlib.Algebra.BigOperators.Intervals

/-! # Blocking and interpolation of void probabilities

We separate the observations at sample size n(p+q) into n consecutive groups,
retaining p observations and omitting q observations from each group. The
additional modulus appearing in the repaired triangular-array lemma controls
the observations common to two rows.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators symmDiff

namespace ExtremalQR.PointProcess

/-- An interval of consecutive observations contains no hits. -/
def chunkVoid {Ω : Type*} (A : ℕ → Set Ω) (start length : ℕ) : Set Ω :=
  (⋃ i ∈ Finset.range length, A (start+i))ᶜ

/-- The first k retained blocks contain no hits. -/
def retainedVoid {Ω : Type*} (A : ℕ → Set Ω) (p q k : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range k, chunkVoid A (j*(p+q)) p

private theorem measurable_chunk {Ω : Type*} [MeasurableSpace Ω] (A : ℕ → Set Ω)
    (h : ∀ t, MeasurableSet (A t)) (start len : ℕ) : MeasurableSet (chunkVoid A start len) :=
  (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => h (start+i)).compl

/-- Removing q points per block changes a void probability by at most nq times
the stationary marginal hit probability. -/
theorem discarded_gap_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : ℕ → Set Ω) (h : ∀ t, MeasurableSet (A t)) (a : ℝ) (ha : ∀ t, P.real (A t) = a)
    (n p q : ℕ) (hwidth : 0 < p+q) :
    |P.real (retainedVoid A p q n) - P.real (chunkVoid A 0 (n*(p+q)))| ≤
      (n : ℝ) * q * a := by
  let full := chunkVoid A 0 (n*(p+q))
  let kept := retainedVoid A p q n
  have hsub : full ⊆ kept := by
    intro ω hω
    simp only [full, chunkVoid, mem_compl_iff, mem_iUnion, Finset.mem_range, zero_add,
      not_exists] at hω
    simp only [kept, retainedVoid, chunkVoid, mem_iInter, mem_compl_iff, mem_iUnion,
      Finset.mem_range, not_exists]
    intro j hj i hi
    apply hω
    have hle := Nat.mul_le_mul_right (p+q) (show j+1 ≤ n by omega)
    rw [Nat.succ_mul] at hle
    omega
  let G (j : ℕ) := ⋃ i ∈ Finset.range q, A (j*(p+q)+p+i)
  have hdiff : kept \ full ⊆ ⋃ j ∈ Finset.range n, G j := by
    intro ω hω
    obtain ⟨hk, hf⟩ := hω
    simp only [full, chunkVoid, mem_compl_iff, not_not, mem_iUnion,
      Finset.mem_range, zero_add] at hf
    obtain ⟨t, ht, he⟩ := hf
    let j := t / (p+q)
    let i := t % (p+q)
    have hj : j < n := (Nat.div_lt_iff_lt_mul hwidth).mpr ht
    have hi : i < p+q := Nat.mod_lt _ hwidth
    have hid : j*(p+q)+i = t := by simpa [j, i, Nat.mul_comm] using Nat.div_add_mod t (p+q)
    have hge : p ≤ i := by
      by_contra! hi'
      have hv := mem_iInter.mp (mem_iInter.mp hk j) (Finset.mem_range.mpr hj)
      exact hv (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr hi', hid ▸ he⟩⟩)
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_range.mpr hj, ?_⟩⟩
    refine mem_iUnion.mpr ⟨i-p, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa only [show j*(p+q)+p+(i-p) = t by omega] using he
  change |P.real kept - P.real full| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub)),
    ← measureReal_diff hsub (measurable_chunk A h _ _)]
  calc
    _ ≤ P.real (⋃ j ∈ Finset.range n, G j) := measureReal_mono hdiff
    _ ≤ ∑ j ∈ Finset.range n, P.real (G j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (q : ℝ)*a := by
      apply Finset.sum_le_sum
      intro j _
      apply (measureReal_biUnion_finset_le (μ := P) (Finset.range q)
        (fun i => A (j*(p+q)+p+i))).trans
      simp [ha]
    _ = _ := by simp [mul_assoc]

/-- Extending or changing a row costs at most the sum of the shared-event
symmetric differences plus the sum of the extra marginal hit probabilities. -/
theorem row_interpolation_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : ℕ → Set Ω) (hA : ∀ t, MeasurableSet (A t))
    (hB : ∀ t, MeasurableSet (B t)) (n s : ℕ) (hs : s ≤ n) :
    |P.real (chunkVoid A 0 n) - P.real (chunkVoid B 0 s)| ≤
      (∑ i ∈ Finset.range s, P.real (A i ∆ B i)) +
      ∑ j ∈ Finset.range (n-s), P.real (A (s+j)) := by
  let U (C : ℕ → Set Ω) (k : ℕ) := ⋃ i ∈ Finset.range k, C i
  have hm (C : ℕ → Set Ω) (hC : ∀ t, MeasurableSet (C t)) (k : ℕ) :
      MeasurableSet (U C k) := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hC i
  have hone : |P.real (U A s) - P.real (U B s)| ≤ ∑ i ∈ Finset.range s, P.real (A i ∆ B i) := by
    apply (abs_measureReal_sub_le_measureReal_symmDiff (hm A hA s).nullMeasurableSet
      (hm B hB s).nullMeasurableSet).trans
    exact (measureReal_mono (μ := P) biSup_symmDiff_biSup_le).trans (measureReal_biUnion_finset_le _ _)
  have hsub : U A s ⊆ U A n := by
    intro ω hω
    simp only [U, mem_iUnion, Finset.mem_range] at *
    obtain ⟨i, hi, he⟩ := hω
    exact ⟨i, lt_of_lt_of_le hi hs, he⟩
  have hdiff : (U A n \ U A s) ⊆ ⋃ j ∈ Finset.range (n-s), A (s+j) := by
    rintro ω ⟨hin,hout⟩
    simp only [U, mem_iUnion, Finset.mem_range] at *
    obtain ⟨i, hi, he⟩ := hin
    have hige : s ≤ i := by by_contra! h; exact hout ⟨i,h,he⟩
    refine ⟨i-s, by omega, ?_⟩
    rwa [show s+(i-s)=i by omega]
  have htail : |P.real (U A n) - P.real (U A s)| ≤
      ∑ j ∈ Finset.range (n-s), P.real (A (s+j)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub)),
      ← measureReal_diff hsub (hm A hA s)]
    exact (measureReal_mono hdiff).trans (measureReal_biUnion_finset_le _ _)
  have heq (C : ℕ → Set Ω) (hC : ∀ t, MeasurableSet (C t)) (k : ℕ) :
      P.real (chunkVoid C 0 k) = 1 - P.real (U C k) := by
    simpa only [chunkVoid, zero_add, U, measureReal_univ_eq_one] using measureReal_compl (μ := P) (hm C hC k)
  rw [heq A hA, heq B hB, show 1-P.real (U A n)-(1-P.real (U B s)) =
    -(P.real (U A n)-P.real (U B s)) by ring, abs_neg]
  exact (abs_sub_le _ (P.real (U A s)) _).trans (by linarith)

/-- In a stationary row, there are k-d pairs of observations at separation d.
The index l below represents separation l+1. -/
theorem stationary_pairs_by_lag (D : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, D (j-i)) =
      ∑ l ∈ Finset.range k, ((k-(l+1) : ℕ) : ℝ) * D (l+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun l => ((k+1-(l+1) : ℕ) : ℝ)*D (l+1))]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have href : (∑ i ∈ Finset.range k, D (k-i)) = ∑ i ∈ Finset.range k, D (i+1) := by
      rw [← Finset.sum_range_reflect (fun i => D (i+1)) k]
      apply Finset.sum_congr rfl
      intro i hi
      have : i < k := Finset.mem_range.mp hi
      congr 1
      omega
    rw [href, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have : i < k := Finset.mem_range.mp hi
    have hs : (k+1-(i+1)) = (k-(i+1)) + 1 := by omega
    rw [hs, Nat.cast_add, Nat.cast_one]
    ring

/-- Void convergence along the block rows t_n. The stationarity inputs are the
marginal hit probability, the lag-indexed pair probability, and stationarity
of a fixed-length block's void probability. The mixing inequality need only
hold for a new block and the joint void event of preceding blocks. -/
theorem meyer_block_row_void {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → ℕ → Set Ω) (hA : ∀ n t, MeasurableSet (A n t))
    (p q : ℕ → ℕ) (a α : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (rate : ℝ) (hr : 0 ≤ rate)
    (hw : ∀ n, 0 < p n + q n)
    (hmarg : ∀ n t, P.real (A n t) = a n)
    (hpair : ∀ n i j, i < j → P.real (A n i ∩ A n j) = d n (j-i))
    (hstat : ∀ n j, P.real (chunkVoid (A n) (j*(p n+q n)) (p n)) =
      P.real (chunkVoid (A n) 0 (p n)))
    (hmix : ∀ n j, j < n →
      |P.real (retainedVoid (A n) (p n) (q n) j ∩ chunkVoid (A n) (j*(p n+q n)) (p n)) -
      P.real (retainedVoid (A n) (p n) (q n) j) *
      P.real (chunkVoid (A n) (j*(p n+q n)) (p n))| ≤ α n)
    (hα : Tendsto (fun n : ℕ => (n : ℝ)*α n) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ => (n : ℝ)*((p n : ℝ)+q n)*a n) atTop (𝓝 rate))
    (hgap : Tendsto (fun n : ℕ => (n : ℝ)*(q n : ℝ)*a n) atTop (𝓝 0))
    (hanti : Tendsto (fun n : ℕ => (n : ℝ)*∑ l ∈ Finset.range (p n),
      ((p n-(l+1) : ℕ) : ℝ)*d n (l+1)) atTop (𝓝 0)) :
    Tendsto (fun n => P.real (chunkVoid (A n) 0 (n*(p n+q n)))) atTop
      (𝓝 (Real.exp (-rate))) := by
  let hit (n : ℕ) := ⋃ i ∈ Finset.range (p n), A n i
  have hhit (n : ℕ) : MeasurableSet (hit n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hA n i
  have hf (n : ℕ) : P.real (chunkVoid (A n) 0 (p n)) = 1 - P.real (hit n) := by
    simpa only [hit, chunkVoid, zero_add, measureReal_univ_eq_one] using measureReal_compl (μ := P) (hhit n)
  have hretmean : Tendsto (fun n : ℕ => (n : ℝ) * ∑ i ∈ Finset.range (p n), P.real (A n i))
      atTop (𝓝 rate) := by
    have h := hmean.sub hgap
    rw [sub_zero] at h
    apply h.congr
    intro n
    simp only [hmarg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hanti' : Tendsto (fun n : ℕ => (n : ℝ) * ∑ j ∈ Finset.range (p n),
      ∑ i ∈ Finset.range j, P.real (A n i ∩ A n j)) atTop (𝓝 0) := by
    apply hanti.congr
    intro n
    rw [← stationary_pairs_by_lag]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    exact (hpair n i j (Finset.mem_range.mp hi)).symm
  have hrate := block_intensity_of_anticlustering P A hA p rate hretmean hanti'
  have hk := dependent_blocks_void_limit
    (fun n j => P.real (retainedVoid (A n) (p n) (q n) j))
    (fun n => P.real (hit n)) α (fun n =>
      ⟨measureReal_nonneg, by simpa using measureReal_mono (μ := P) (subset_univ (hit n))⟩)
    (by simp [retainedVoid]) (by
      intro n j hj
      have heq : retainedVoid (A n) (p n) (q n) (j+1) =
          retainedVoid (A n) (p n) (q n) j ∩ chunkVoid (A n) (j*(p n+q n)) (p n) := by
        simp [retainedVoid, Finset.range_succ, inter_comm]
      dsimp only
      rw [heq, ← hf, ← hstat n j]
      exact hmix n j hj) rate hr hrate hα
  apply hk.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ hgap
  intro n
  rw [Real.dist_eq]
  exact discarded_gap_error P (A n) (hA n) (a n) (hmarg n) n (p n) (q n) (hw n)

/-- A full row is compared to a block row at s(n). Only a vanishing total
probability of shared-event changes and a vanishing last segment enter this step. -/
theorem meyer_interpolate_void {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → ℕ → Set Ω) (hA : ∀ n t, MeasurableSet (A n t))
    (s : ℕ → ℕ) (hs : ∀ n, s n ≤ n) (a : ℕ → ℝ) (hmarg : ∀ n t, P.real (A n t) = a n)
    (v : ℝ) (hblock : Tendsto (fun n => P.real (chunkVoid (A (s n)) 0 (s n))) atTop (𝓝 v))
    (hshared : Tendsto (fun n => ∑ t ∈ Finset.range (s n), P.real (A n t ∆ A (s n) t))
      atTop (𝓝 0))
    (htail : Tendsto (fun n => ((n-s n : ℕ) : ℝ)*a n) atTop (𝓝 0)) :
    Tendsto (fun n => P.real (chunkVoid (A n) 0 n)) atTop (𝓝 v) := by
  apply hblock.congr_dist
  have h := hshared.add htail
  rw [add_zero] at h
  apply squeeze_zero (fun _ => dist_nonneg) _ h
  intro n
  rw [dist_comm, Real.dist_eq]
  simpa [hmarg] using row_interpolation_error P (A n) (A (s n)) (hA n) (hA (s n)) n (s n) (hs n)


/-- The gap-to-block ratio q/p makes the expected number of discarded hits vanish
when the expected number of hits in the whole row has a finite limit. -/
theorem discarded_gap_rate (p q : ℕ → ℕ) (a : ℕ → ℝ) (rate : ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n)
    (hratio : Tendsto (fun n => (q n : ℝ) / p n) atTop (𝓝 0))
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * ((p n : ℝ) + q n) * a n) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => (n : ℝ) * q n * a n) atTop (𝓝 0) := by
  have hden := tendsto_const_nhds.add hratio (a := (1:ℝ))
  have hf := hratio.div hden (by norm_num)
  have h := hf.mul hmean
  simp only [add_zero, zero_div, zero_mul] at h
  apply h.congr'
  filter_upwards [hp] with n hn
  have h₁ : 0 < (p n : ℝ) := by exact_mod_cast hn
  have h₂ : 0 < (p n : ℝ) + q n := by positivity
  field_simp
  ring

/-- A row of length n(p_n+q_n) is asymptotic to its preceding block row under
the two ratios in the paper. We express this fact as a ratio of successive rows,
so it can be used with any choice of preceding-row index. -/
theorem block_row_successive_ratio (p q : ℕ → ℕ) (hp : ∀ n, 0 < p n)
    (hq : Tendsto (fun n => (q n : ℝ) / p n) atTop (𝓝 0))
    (hsucc : Tendsto (fun n => (p (n+1) : ℝ) / p n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (((n+1)*(p (n+1)+q (n+1)) : ℕ) : ℝ) /
      ((n*(p n+q n) : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hden := (tendsto_const_nhds (x := (1:ℝ))).add hq
  have hd : Tendsto (fun n => 1 + (q n : ℝ)/p n) atTop (𝓝 1) := by simpa using hden
  have hfactor := (hd.comp (tendsto_add_atTop_nat 1)).div hd one_ne_zero
  have hnat := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  have h := (hnat.mul hsucc).mul hfactor
  simp only [add_zero, mul_one, one_mul, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp₁ : 0 < (p n : ℝ) := by exact_mod_cast hp n
  have hp₂ : 0 < (p (n+1) : ℝ) := by exact_mod_cast hp (n+1)
  have hd₁ : 0 < (p n : ℝ) + q n := by positivity
  push_cast
  field_simp
  ring

/-- When the selected sample size s is asymptotic to n, the unshared tail has
vanishing expected count. -/
theorem interpolation_tail_rate (s : ℕ → ℕ) (hs : ∀ n, s n ≤ n) (a : ℕ → ℝ)
    (rate : ℝ) (hrel : Tendsto (fun n : ℕ => (s n : ℝ)/n) atTop (𝓝 1))
    (hmean : Tendsto (fun n : ℕ => (n : ℝ)*a n) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => ((n-s n : ℕ) : ℝ)*a n) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hrel).mul hmean
  rw [sub_self, zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub (hs n)]
  field_simp
  ring


/-- The last index whose block row fits in the current sample. The default zero
only matters when the set is empty. -/
noncomputable def precedingBlockIndex (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  let S := (Finset.range (n+1)).filter (fun i => t i ≤ n)
  if h : S.Nonempty then S.max' h else 0

/-- Select the last admissible index, as in the repaired lemma. Successive row
lengths need not be monotone: their ratio tending to one suffices for the
selected row to have length asymptotic to the current sample size. -/
theorem preceding_block_rows (t : ℕ → ℕ) (hzero : t 0 = 0)
    (hge : ∀ i, i ≤ t i)
    (hr : Tendsto (fun i => (t (i+1) : ℝ) / t i) atTop (𝓝 1)) :
    let k := precedingBlockIndex t
    Tendsto k atTop atTop ∧ (∀ n, t (k n) ≤ n) ∧
      (∀ n, n < t (k n+1)) ∧ Tendsto (fun n : ℕ => (t (k n) : ℝ)/n) atTop (𝓝 1) := by
  classical
  let S (n : ℕ) := (Finset.range (n+1)).filter (fun i => t i ≤ n)
  have hne (n : ℕ) : (S n).Nonempty := ⟨0, by simp [S, hzero]⟩
  let k := precedingBlockIndex t
  have hkmax (n : ℕ) : k n = (S n).max' (hne n) := by
    exact dif_pos (hne n)
  have hmem (n : ℕ) : k n ∈ S n := hkmax n ▸ Finset.max'_mem _ _
  have hlo (n : ℕ) : t (k n) ≤ n := (Finset.mem_filter.mp (hmem n)).2
  have hhi (n : ℕ) : n < t (k n+1) := by
    by_contra! h
    have hh : k n+1 ≤ n := (hge _).trans h
    have hm : k n+1 ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
    have hm' := Finset.le_max' (S n) _ hm
    rw [← hkmax] at hm'
    omega
  have hk : Tendsto k atTop atTop := by
    rw [tendsto_atTop]
    intro i
    filter_upwards [eventually_ge_atTop (t i)] with n hn
    rw [hkmax]
    apply Finset.le_max' (S n)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hge i; omega), hn⟩
  refine ⟨hk, hlo, hhi, ?_⟩
  have hinv := (hr.comp hk).inv₀ one_ne_zero
  simp only [Function.comp_apply, inv_div, inv_one] at hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change (t (k n) : ℝ)/t (k n+1) ≤ (t (k n) : ℝ)/n
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hn)
    exact_mod_cast (hhi n).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_one (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by exact_mod_cast hlo n)


/-- Condition (a) allows any exponent r ≥ 1. The linear error budget used
in multiplying block probabilities follows by comparison at n ≥ 1. -/
theorem linear_mixing_rate_of_power (α : ℕ → ℝ) (hα : ∀ n, 0 ≤ α n)
    (r : ℝ) (hr : 1 ≤ r)
    (h : Tendsto (fun n : ℕ => (n : ℝ)^r * α n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)*α n) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (hα n)) _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply mul_le_mul_of_nonneg_right _ (hα n)
  simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) hr

/-- The void-probability conclusion of the corrected Meyer argument, for one
measurable test set. Every A(T,t) is the hit event of observation t in row T.
The block mean, the dependence and pair bounds, and the shared-event condition are
the inputs. There is no assumed limit for void probabilities. -/
theorem meyer_full_sequence_void {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → ℕ → Set Ω) (hA : ∀ T i, MeasurableSet (A T i))
    (p q : ℕ → ℕ) (hp : ∀ n, 0 < p n)
    (hq : Tendsto (fun n => (q n : ℝ)/p n) atTop (𝓝 0))
    (hsucc : Tendsto (fun n => (p (n+1) : ℝ)/p n) atTop (𝓝 1))
    (a α : ℕ → ℝ) (d : ℕ → ℕ → ℝ) (rate : ℝ) (hr : 0 ≤ rate)
    (hmarg : ∀ T i, P.real (A T i) = a T)
    (hmean : Tendsto (fun T : ℕ => (T : ℝ)*a T) atTop (𝓝 rate)) :
    let t := fun n => n*(p n+q n)
    let k := precedingBlockIndex t
    (∀ n i j, i < j → P.real (A (t n) i ∩ A (t n) j) = d n (j-i)) →
    (∀ n j, P.real (chunkVoid (A (t n)) (j*(p n+q n)) (p n)) =
      P.real (chunkVoid (A (t n)) 0 (p n))) →
    (∀ n j, j < n →
      |P.real (retainedVoid (A (t n)) (p n) (q n) j ∩ chunkVoid (A (t n)) (j*(p n+q n)) (p n)) -
      P.real (retainedVoid (A (t n)) (p n) (q n) j) *
      P.real (chunkVoid (A (t n)) (j*(p n+q n)) (p n))| ≤ α n) →
    Tendsto (fun n : ℕ => (n : ℝ)*α n) atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (n : ℝ)*∑ l ∈ Finset.range (p n),
      ((p n-(l+1) : ℕ) : ℝ)*d n (l+1)) atTop (𝓝 0) →
    Tendsto (fun T => ∑ i ∈ Finset.range (t (k T)), P.real (A T i ∆ A (t (k T)) i))
      atTop (𝓝 0) →
    Tendsto (fun T => P.real (chunkVoid (A T) 0 T)) atTop (𝓝 (Real.exp (-rate))) := by
  intro t k hpair hstat hmix hα hanti hshared
  have hwidth (n : ℕ) : 0 < p n+q n := by have := hp n; omega
  have hge (n : ℕ) : n ≤ t n := Nat.le_mul_of_pos_right _ (hwidth n)
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨hk, hlo, _, hrel⟩ := preceding_block_rows t (by simp [t]) hge
    (block_row_successive_ratio p q hp hq hsucc)
  have hblockmean : Tendsto (fun n : ℕ => (n : ℝ)*((p n : ℝ)+q n)*a (t n)) atTop (𝓝 rate) := by
    simpa [t, Function.comp_def] using hmean.comp ht
  have hblocks := meyer_block_row_void P (fun n => A (t n)) (fun n => hA (t n)) p q
    (fun n => a (t n)) α d rate hr hwidth (fun n => hmarg (t n))
    hpair hstat hmix hα hblockmean (discarded_gap_rate p q _ _ (.of_forall hp) hq hblockmean) hanti
  exact meyer_interpolate_void P A hA (t ∘ k) hlo a hmarg _
    (hblocks.comp hk) hshared (interpolation_tail_rate (t ∘ k) hlo a rate hrel hmean)

end ExtremalQR.PointProcess
