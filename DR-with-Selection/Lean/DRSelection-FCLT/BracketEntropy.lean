import ScoreMeshes
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace DRSelection.FCLT.Brackets

/-- The dyadic square-root-log bracketing sum is finite in every fixed
parameter dimension. Its terms are computed from the finite grids themselves. -/
theorem dyadic_entropy_summable (d : ℕ) :
    Summable (fun k : ℕ => (1/2:ℝ)^k *
      Real.sqrt (Real.log (Fintype.card (Mesh d (2^k)) : ℝ))) := by
  let C := ((d:ℝ)+2) * Real.log 2
  have hrate : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have hgeom : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_norm_lt_one hrate
  have hkgeom : Summable (fun k : ℕ => (k:ℝ)*(1/2:ℝ)^k) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hrate)
  have hdom : Summable (fun k : ℕ => ((k:ℝ)*(1/2:ℝ)^k + (1/2:ℝ)^k) * (C+1)) :=
    (hkgeom.add hgeom).mul_right _
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (Real.sqrt_nonneg _)) _ hdom
  intro k
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h1 : (2:ℝ)^k+1 ≤ 2^(k+1) := by rw [pow_succ]; linarith
  have hsq : (2:ℝ)^(2*k)+1 ≤ 2^(2*(k+1)) := by
    rw [show 2*(k+1) = 2*k+2 by omega,pow_add]
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*k)]
  have hcard : (Fintype.card (Mesh d (2^k)) : ℝ) ≤ (2:ℝ)^((k+1)*(d+2)) := by
    simp only [mesh_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [← pow_mul, mul_comm k 2]
    have hbound := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 d) hsq (by positivity) (by positivity)
    convert hbound using 1
    rw [← pow_mul, ← pow_add]
    ring_nf
  have hcardpos : 0 < (Fintype.card (Mesh d (2^k)):ℝ) := by rw [mesh_count]; positivity
  have hlog := Real.log_le_log hcardpos hcard
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : Real.log (Fintype.card (Mesh d (2^k)):ℝ) ≤ ((k:ℝ)+1)*C := by
    dsimp [C]; linarith
  have hsqrt : Real.sqrt (Real.log (Fintype.card (Mesh d (2^k)):ℝ)) ≤ ((k:ℝ)+1)*(C+1) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · apply hL.trans
      have ht : 1 ≤ ((k:ℝ)+1)*(C+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) k, mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hC]
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((k:ℝ)+1)*(C+1)), Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ ≤ (1/2:ℝ)^k * (((k:ℝ)+1)*(C+1)) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = _ := by ring

end DRSelection.FCLT.Brackets
