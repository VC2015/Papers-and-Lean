import GenericML.MedianTests
import GenericML.Risk
import Mathlib.Order.Interval.Finset.Fin

/-! Sharpness of the finite-split median absolute-error inequality.
The collection is already sorted: j estimates are zero and j+1 are one.
At target zero the central median has error one, while the average absolute
error tends to one half as j increases. -/
open Finset
namespace GenericML.MedianRiskSharpness
open FiniteSplits MedianTests
noncomputable section

private def middle (j : ℕ) : Fin (2*j+1) := ⟨j,by omega⟩

def splitValues (j : ℕ) (i : Fin (2*j+1)) : ℝ := if middle j ≤ i then 1 else 0

/-- These are the exact median and mean absolute error for all finite
members of the sequence, using the paper's interpolated quantile. -/
theorem medianAndAverage (j : ℕ) :
    median (by omega) (splitValues j) = 1 ∧
      average (fun i => |splitValues j i-0|) = ((j:ℝ)+1)/(2*j+1) := by
  have mono : Monotone (splitValues j) := by
    intro i k hik
    by_cases hi : middle j ≤ i
    · simp [splitValues,hi,hi.trans hik]
    · by_cases hj : middle j ≤ k <;> simp [splitValues,hi,hj]
  have half : (1/2:ℝ)*((2*j+1 : ℕ):ℝ) = (j:ℝ)+1/2 := by push_cast; ring
  have fl : ⌊(1/2:ℝ)*((2*j+1 : ℕ):ℝ)⌋₊ = j := by
    rw [half]
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  have ce : ⌈(1/2:ℝ)*((2*j+1 : ℕ):ℝ)⌉₊ = j+1 := by
    rw [half]
    apply (Nat.ceil_eq_iff (by omega)).2
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  have lo : loRank (by omega : 0<2*j+1) (1/2) (by norm_num) (by norm_num) = middle j := by
    apply Fin.ext
    change ⌈(1/2:ℝ)*((2*j+1 : ℕ):ℝ)⌉₊-1=j
    rw [ce,Nat.add_sub_cancel]
  have hi : hiRank (by omega : 0<2*j+1) (1/2) (by norm_num) (by norm_num) = middle j :=
    Fin.ext fl
  constructor
  · rw [middle_pair,ordered_eq_self _ mono,lo,hi]
    norm_num [splitValues]
  · have absval (i : Fin (2*j+1)) : |splitValues j i-0| = if middle j ≤ i then (1:ℝ) else 0 := by
      by_cases h : middle j ≤ i <;> simp [splitValues,h]
    simp only [average,absval,sum_boole]
    have all : univ.filter (fun i : Fin (2*j+1) => middle j ≤ i) = Ici (middle j) := by
      ext i; simp
    rw [all,Fin.card_Ici]
    have count : 2*j+1 - (middle j).val = j+1 := by simp only [middle]; omega
    rw [count]
    push_cast
    rfl

/-- Every proposed multiplicative constant below two fails on a finite
split collection, already at the fixed target zero. -/
theorem factorTwoSharp {c : ℝ} (hc : c<2) :
    ∃ (k : ℕ) (hk : 0<k) (x : Fin k → ℝ),
      c*average (fun i => |x i-0|) < |quantile hk x (1/2) (by norm_num) (by norm_num)-0| := by
  have pos : 0<2-c := sub_pos.mpr hc
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(2-c))
  have large := (div_lt_iff₀ pos).mp hj
  obtain ⟨med,avg⟩ := medianAndAverage j
  refine ⟨2*j+1,by omega,splitValues j,?_⟩
  change c*average (fun i => |splitValues j i-0|) < |median _ (splitValues j)-0|
  rw [med,avg,sub_zero,abs_one,←mul_div_assoc]
  apply (div_lt_iff₀ (show 0<2*(j:ℝ)+1 by positivity)).2
  nlinarith

end
end GenericML.MedianRiskSharpness
