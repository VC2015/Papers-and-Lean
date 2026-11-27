import GenericML.Risk
import GenericML.MedianTests
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith

/-! A sharp additive version of the median-risk inequality. The argument
applies to every chosen center, hence also to the paper's midpoint median. -/
open Finset
namespace GenericML.MedianContraction
open GenericML.FiniteSplits
noncomputable section

private theorem avgSub {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (t : ℝ) :
    average (fun i => x i-t) = average x-t := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [average,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
private theorem subAvg {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (t : ℝ) :
    average (fun i => t-x i) = t-average x := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [average,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring
theorem sharpAdditive {k : ℕ} (hk : 0<k) (x : Fin k→ℝ) (m t : ℝ) :
    |m-t| ≤ average (fun i => |x i-t|) + |m-average x| := by
  have h : |average x-t| ≤ average (fun i => |x i-t|) := by
    rw [← avgSub hk]
    unfold average
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have tri := abs_add_le (m-average x) (average x-t)
  rw [sub_add_sub_cancel] at tri
  linarith

/-- The smallest additive allowance uniform in the target equals the
absolute distance from the chosen center to the split mean. -/
theorem uniformTargets {k : ℕ} (hk : 0<k) (x : Fin k→ℝ) (m a : ℝ) :
    (∀ t, |m-t| ≤ average (fun i => |x i-t|) + a) ↔ |m-average x| ≤ a := by
  constructor
  · intro h
    let R := |m| + ∑ i, |x i|
    have hR : |m| ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have hX (i : Fin k) : |x i| ≤ R := by
      have z := Finset.single_le_sum (f:=fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      dsimp [R]
      linarith [abs_nonneg m]
    have up := h R
    have dn := h (-R)
    have up' : (fun i => |x i-R|) = (fun i => R-x i) := by
      funext i
      rw [abs_of_nonpos (sub_nonpos.mpr ((le_abs_self _).trans (hX i)))]
      ring
    have dn' : (fun i => |x i-(-R)|) = (fun i => x i-(-R)) := by
      funext i
      exact abs_of_nonneg (by linarith [neg_abs_le (x i),hX i])
    rw [up',subAvg hk,abs_of_nonpos (sub_nonpos.mpr ((le_abs_self _).trans hR))] at up
    rw [dn',avgSub hk,abs_of_nonneg (by linarith [neg_abs_le m])] at dn
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro ha t
    exact (sharpAdditive hk x m t).trans (by linarith)

theorem unitForMedian {k : ℕ} (hk : 0<k) (x : Fin k→ℝ) :
    let m := quantile hk x (1/2) (by norm_num) (by norm_num)
    (∀ t, |m-t| ≤ average (fun i => |x i-t|)) ↔ m=average x := by
  intro m
  simpa [sub_eq_zero] using uniformTargets hk x m 0

/-- Pair the splits by a permutation. If every pair has the same midpoint,
the paper's central median and split mean are both this midpoint. -/
theorem complementaryPairs {j : ℕ} (hj : 0<j) (x : Fin (2*j)→ℝ)
    (π : Equiv.Perm (Fin (2*j))) (c : ℝ) (sumPair : ∀ i, x i+x (π i)=2*c) :
    GenericML.MedianTests.median (by omega) x = c ∧ average x = c := by
  classical
  have hk : 0<2*j := by omega
  let σ := (Fin.revPerm.trans (Tuple.sort x)).trans π
  have form (i : Fin (2*j)) : x (σ i) = 2*c - ordered x i.rev := by
    change x (π ((Tuple.sort x) i.rev)) = 2*c - x ((Tuple.sort x) i.rev)
    linarith [sumPair ((Tuple.sort x) i.rev)]
  have mono : Monotone (x ∘ σ) := by
    intro i k h
    change x (σ i) ≤ x (σ k)
    rw [form,form]
    exact sub_le_sub_left (Tuple.monotone_sort x (Fin.rev_le_rev.2 h)) _
  have ref (i : Fin (2*j)) : ordered x i + ordered x i.rev=2*c := by
    have eqn := congrFun (Tuple.unique_monotone mono (Tuple.monotone_sort x)) i
    change x (σ i)=ordered x i at eqn
    linarith [form i]
  have half : (1/2:ℝ)*((2*j:ℕ):ℝ) = (j:ℝ) := by push_cast; ring
  have rev : (loRank hk (1/2) (by norm_num) (by norm_num)).rev =
      hiRank hk (1/2) (by norm_num) (by norm_num) := by
    apply Fin.ext
    change 2*j-((⌈(1/2:ℝ)*((2*j:ℕ):ℝ)⌉₊-1)+1) = ⌊(1/2:ℝ)*((2*j:ℕ):ℝ)⌋₊
    rw [half,Nat.ceil_natCast,Nat.floor_natCast]
    omega
  constructor
  · rw [GenericML.MedianTests.middle_pair,← rev]
    linarith [ref (loRank hk (1/2) (by norm_num) (by norm_num))]
  · have sums : (∑ i, (x i+x (π i))) = ∑ _ : Fin (2*j), 2*c := Finset.sum_congr rfl (fun i _ => sumPair i)
    rw [Finset.sum_add_distrib, Equiv.sum_comp π x, sum_const,card_univ,nsmul_eq_mul] at sums
    simp only [Fintype.card_fin] at sums
    unfold average
    apply (div_eq_iff (by exact_mod_cast hk.ne' : ((2*j:ℕ):ℝ) ≠ 0)).mpr
    linarith only [sums]

/-- Use all six evaluation pairs of four independent fair bits. The estimate
is one exactly when the evaluation pair contains a one. The middle two of six
binary values have sum 2, 1 or 0 as the count exceeds, equals or falls below 3. -/
private def hit (a b : Nat) := max a b
private def counts (a b c d : Nat) :=
  hit a b + hit a c + hit a d + hit b c + hit b d + hit c d
private def twiceMedian (s : Nat) := (if 3 ≤ s then 1 else 0) + (if 4 ≤ s then 1 else 0)
private def fair4 (f : Nat → Nat → Nat → Nat → Nat) :=
  ([0,1].map (fun a => ([0,1].map (fun b => ([0,1].map (fun c =>
    ([0,1].map (fun d => f a b c d)).sum)).sum)).sum)).sum

/-- At target zero the expected median loss is 26/(2·16)=13/16,
while a uniformly selected pair has expected loss 72/(6·16)=3/4. -/
theorem allBalancedSplitsCounterexample :
    fair4 (fun a b c d => twiceMedian (counts a b c d)) = 26 ∧ fair4 counts = 72 := by decide

end
end GenericML.MedianContraction
