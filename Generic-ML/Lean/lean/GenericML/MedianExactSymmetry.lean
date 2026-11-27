import GenericML.MedianContraction
import Mathlib.Data.List.Count

/-! Under the uniform split distribution, central symmetry means that the
estimates and their reflections have the same multiplicities. The midpoint
median and the average then equal the center for every nonempty sample size. -/
open Finset
namespace GenericML.MedianExactSymmetry
open FiniteSplits MedianTests
noncomputable section

/-- Reversing the lower central rank gives the upper central rank. The ranks
coincide for an odd sample and are adjacent for an even sample. -/
theorem centralRanks_rev {k : ℕ} (hk : 0<k) :
    (loRank hk (1/2) (by norm_num) (by norm_num)).rev = hiRank hk (1/2) (by norm_num) (by norm_num) := by
  let u := (1/2:ℝ)*(k:ℝ)
  have pos : 0<u := mul_pos (by norm_num) (Nat.cast_pos.mpr hk)
  have twice : 2*u = (k:ℝ) := by dsimp [u]; ring
  have a : k < ⌈u⌉₊ + ⌊u⌋₊ + 1 := by
    exact_mod_cast (show (k:ℝ) < (⌈u⌉₊:ℝ)+(⌊u⌋₊:ℝ)+1 by linarith [Nat.le_ceil u,Nat.lt_floor_add_one u])
  have b : ⌈u⌉₊ + ⌊u⌋₊ < k+1 := by
    exact_mod_cast (show (⌈u⌉₊:ℝ)+(⌊u⌋₊:ℝ) < (k:ℝ)+1 by linarith [Nat.ceil_lt_add_one pos.le,Nat.floor_le pos.le])
  have hc := Nat.ceil_pos.mpr pos
  apply Fin.ext
  change k-((⌈u⌉₊-1)+1)=⌊u⌋₊
  omega

/-- Equality of the empirical distributions before and after reflection pairs
opposite order statistics. Their sum is twice the center even in the presence
of ties. Summing the same reflection identity identifies the mean. -/
theorem median_mean_of_reflection {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (c : ℝ)
    (symmetric : (List.ofFn (fun i => 2*c-x i)).Perm (List.ofFn x)) :
    median hk x = c ∧ average x = c := by
  classical
  let y := fun i => 2*c-x i
  let σ : Equiv.Perm (Fin k) := Fin.revPerm.trans (Tuple.sort x)
  have mono : Monotone (y ∘ σ) := by
    intro i j h
    exact sub_le_sub_left (Tuple.monotone_sort x (Fin.rev_le_rev.2 h)) _
  have eqn : y ∘ σ = ordered x := List.ofFn_injective <| List.eq_of_perm_of_sorted
    (((σ.ofFn_comp_perm y).trans symmetric).trans ((Tuple.sort x).ofFn_comp_perm x).symm)
    mono.ofFn_sorted (Tuple.monotone_sort x).ofFn_sorted
  have ref (i : Fin k) : ordered x i + ordered x i.rev = 2*c := by
    have h := congrFun eqn i
    change 2*c-ordered x i.rev=ordered x i at h
    linarith
  constructor
  · rw [middle_pair,← centralRanks_rev hk]
    linarith [ref (loRank hk (1/2) (by norm_num) (by norm_num))]
  · have h := symmetric.sum_eq
    simp only [List.sum_ofFn,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    unfold average
    apply (div_eq_iff (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)).mpr
    linarith only [h]

/-- For uniform split weights the equality of multiplicities at `a` and its
reflection is central symmetry of the empirical probability distribution. -/
theorem median_mean_of_counts {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (c : ℝ)
    (symmetry : ∀ a : ℝ, (List.ofFn x).count (2*c-a) = (List.ofFn x).count a) :
    median hk x = c ∧ average x = c := by
  apply median_mean_of_reflection hk x c
  apply List.perm_iff_count.mpr
  intro a
  let r := fun t : ℝ => 2*c-t
  have inv : Function.Involutive r := fun t => by dsimp [r]; ring
  have count := List.count_map_of_injective (List.ofFn x) r inv.injective (r a)
  rw [inv a, List.map_ofFn] at count
  exact count.trans (symmetry a)

/-- A permutation matching equal and opposite deviations supplies central
symmetry directly, without requiring a separate pairing of tied values. -/
theorem median_mean_of_matching {k : ℕ} (hk : 0<k) (x : Fin k → ℝ) (π : Equiv.Perm (Fin k))
    (c : ℝ) (pair : ∀ i, x i+x (π i)=2*c) : median hk x = c ∧ average x = c := by
  apply median_mean_of_reflection hk x c
  have eqn : (fun i => 2*c - x i) = x ∘ π := funext (fun i => by
    change 2*c-x i = x (π i); linarith [pair i])
  rw [eqn]
  exact π.ofFn_comp_perm x

end
end GenericML.MedianExactSymmetry
