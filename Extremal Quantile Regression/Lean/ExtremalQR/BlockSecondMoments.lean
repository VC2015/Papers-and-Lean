import ExtremalQR.ScoreCovarianceSum
open Finset Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

/-- On every subset of observation dates, the error in replacing the
quadratic moment by the sum of its diagonal terms is bounded by the
number of selected dates times the absolute lag sum, in both time orders. -/
theorem subset_second_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (X i) 2 P) (v : ℕ → ℝ)
    (lags : ∀ i j, i ≤ j → (∫ w, X i w*X j w ∂P) = v (j-i))
    (n : ℕ) (S : Finset ℕ) (subset : S ⊆ Finset.range n) :
    |(∫ w, (∑ i ∈ S, X i w)^2 ∂P) - S.card*v 0| ≤
      2*(S.card:ℝ)*(∑ s ∈ Finset.Ico 1 n, |v s|) := by
  classical
  let a (i j : ℕ) := ∫ w, X i w*X j w ∂P
  have sym i j : a i j = a j i := by simp only [a,mul_comm]
  have diag i : a i i = v 0 := by simpa [a] using lags i i le_rfl
  let c (i j : ℕ) := if i < j then a i j else 0
  have split i j : a i j = c i j+c j i+(if i=j then v 0 else 0) := by
    by_cases e : i=j
    · subst j; simp [c,diag]
    · rcases lt_or_gt_of_ne e with h | h <;> simp [c,h,h.asymm,e,sym]
  have form : (∫ w, (∑ i ∈ S, X i w)^2 ∂P) - S.card*v 0 = 2*(∑ i ∈ S, ∑ j ∈ S, c i j) := by
    simp only [pow_two,Finset.sum_mul_sum]
    have ip i j : Integrable (fun w => X i w*X j w) P := (lp i).integrable_mul (lp j)
    rw [integral_finset_sum S fun i _ => integrable_finset_sum S fun j _ => ip i j]
    simp_rw [integral_finset_sum S fun j _ => ip _ j]
    change (∑ i ∈ S, ∑ j ∈ S, a i j) - _ = _
    conv_lhs => enter [1,2,i,2,j]; rw [split i j]
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_mem,Finset.inter_self,
      Finset.sum_const,nsmul_eq_mul]
    rw [Finset.sum_comm (f := fun i j => c j i)]; ring
  have row i (hi : i ∈ S) : (∑ j ∈ S, |c i j|) ≤ ∑ s ∈ Finset.Ico 1 n, |v s| := by
    have b := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |c i j|) subset (fun j _ _ => abs_nonneg _)
    apply b.trans
    have eq j : |c i j| = if i < j then |v (j-i)| else 0 := by
      by_cases h : i < j
      · simp only [c,if_pos h,a,lags i j h.le]
      · simp [c,h]
    simp_rw [eq]
    rw [← Finset.sum_filter]
    have I : (Finset.range n).filter (fun j => i < j) = Finset.Ico (i+1) n := by
      ext j; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]; omega
    rw [I,Finset.sum_Ico_eq_sum_range,Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_assoc,Nat.add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => abs_nonneg _)
  rw [form,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum row).trans_eq (by simp)

/-- The common path law gives the same lag moment after every time shift. -/
theorem stationary_score_lags {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (Z : ℕ → Ω → E) (mZ : ∀ i, Measurable (Z i))
    (stat : ∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w))
    (f : E → ℝ) (mf : Measurable f) (i j : ℕ) (h : i ≤ j) :
    (∫ w, f (Z i w)*f (Z j w) ∂P) = ∫ w, f (Z 0 w)*f (Z (j-i) w) ∂P := by
  let g := fun z : ℕ → E => f (z 0)*f (z (j-i))
  have mg : Measurable g := (mf.comp (measurable_pi_apply _)).mul (mf.comp (measurable_pi_apply _))
  have eq := congrArg (fun Q : Measure (ℕ → E) => ∫ z, g z ∂Q) (stat i)
  simp only [integral_map (measurable_pi_lambda _ fun k => mZ (i+k)).aemeasurable mg.aestronglyMeasurable,
    integral_map (measurable_pi_lambda _ mZ).aemeasurable mg.aestronglyMeasurable,g,Nat.add_zero,
    Nat.add_sub_of_le h] at eq
  simpa only [show i+(j-i)=j by omega] using eq
end
end ExtremalQR.PointProcess
