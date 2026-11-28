import ExtremalQR.RegressionScoreEnvelope

/-! Summing lag estimates over the sample does not require a common
starting date. The diagonal then gives the covariance of the normalized
score sums, including cross-level covariances. -/
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

private theorem upper_covariances (p : ℕ → ℝ) (pos : ∀ᶠ n in atTop, 0 < p n)
    (a : ℕ → ℕ → ℕ → ℝ)
    (lim : ∀ i : ℕ → ℕ, Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n (i n) (i n+s)|)/p n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j then |a n i j| else 0)/((n:ℝ)*p n)) atTop (𝓝 0) := by
  classical
  let row := fun n i => ∑ s ∈ Finset.Ico 1 n, |a n i (i+s)|
  choose start _ mx using fun n => Finset.exists_max_image (Finset.range (n+1)) (row n) ⟨0,by simp⟩
  have bound (n i) (hi : i ∈ Finset.range n) : (∑ j ∈ Finset.range n, if i < j then |a n i j| else 0) ≤ row n (start n) := by
    apply le_trans _ (mx n i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))
    rw [← Finset.sum_filter]
    have eq : (Finset.range n).filter (fun j => i < j) = Finset.Ico (i+1) n := by
      ext j; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]; omega
    rw [eq,Finset.sum_Ico_eq_sum_range]
    dsimp only [row]
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [Nat.add_assoc]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
  apply squeeze_zero' _ _ (lim start)
  · filter_upwards [pos] with n hn
    apply div_nonneg _ (mul_nonneg (Nat.cast_nonneg n) hn.le)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity
  · filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n hp hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ (mul_pos hn' hp)).mpr
    have b := Finset.sum_le_sum (bound n)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
    apply b.trans_eq
    change (n:ℝ)*row n (start n) = row n (start n)/p n*(n*p n)
    field_simp; ring

/-- Recover the covariance of the full score sums from the one-observation
diagonal and the two time orders of the lag bound. -/
theorem score_covariance_sum (p : ℕ → ℝ) (pos : ∀ᶠ n in atTop, 0 < p n)
    (a : ℕ → ℕ → ℕ → ℝ) (v : ℕ → ℝ) (D : ℝ) (diag : ∀ n i, a n i i = v n)
    (vd : Tendsto (fun n => v n/p n) atTop (𝓝 D))
    (forward : ∀ i : ℕ → ℕ, Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n (i n) (i n+s)|)/p n) atTop (𝓝 0))
    (backward : ∀ i : ℕ → ℕ, Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n (i n+s) (i n)|)/p n) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a n i j)/((n:ℝ)*p n)) atTop (𝓝 D) := by
  classical
  let U (a : ℕ → ℕ → ℕ → ℝ) n := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then a n i j else 0
  let b := fun n i j => a n j i
  have one (f : ℕ → ℕ → ℕ → ℝ) (h : ∀ i : ℕ → ℕ, Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |f n (i n) (i n+s)|)/p n) atTop (𝓝 0)) :
      Tendsto (fun n => U f n/((n:ℝ)*p n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (upper_covariances p pos f h)
    filter_upwards [pos] with n hp
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hp.le)]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg n) hp.le)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have eq (n) : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, a n i j) = U a n+U b n+(n:ℝ)*v n := by
    have term i j : a n i j = (if i < j then a n i j else 0)+(if j < i then a n i j else 0)+
        (if i = j then a n i j else 0) := by split_ifs <;> first | omega | simp_all
    conv_lhs => enter [2,i,2,j]; rw [term i j]
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,diag,Finset.sum_ite_of_true,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    congr 1
    · exact congrArg (_ + ·) (Finset.sum_comm)
    · simp [Finset.sum_congr rfl (fun i (hi : i ∈ Finset.range n) => if_pos (Finset.mem_range.mp hi) : ∀ i ∈ Finset.range n, (if i < n then v n else 0) = v n)]
  have lim := ((one a forward).add (one b backward)).add vd
  simp only [zero_add] at lim
  apply lim.congr'
  filter_upwards [pos,eventually_gt_atTop (0:ℕ)] with n hp hn
  rw [eq]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hp.ne',hn']; ring
end
end ExtremalQR.PointProcess
