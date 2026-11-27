import ThresholdPrefix
open Finset
open DRSelection.Inference DRSelection.Inference.GridConsistency
noncomputable section
namespace DRSelection.ThresholdLimit

/-- The threshold process is the root-n scaled bootstrap update with its raw
Gaussian multipliers centered by their empirical mean. -/
theorem centered_eq_root_increment {n : ℕ} {V : Type*} (Y b : Fin n → ℝ) (w : Fin n → V → ℝ)
    (y : ℝ) (v : V) :
    centered Y b w y v = Real.sqrt n * increment
      (fun i => w i v - (n:ℝ)⁻¹ * ∑ l, w l v) (cut Y b y) := by
  by_cases hn : n=0
  · subst n; simp [centered,raw,weightedPrefix,increment,avg_eq]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))).ne'
  have hfac : Real.sqrt n * (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    field_simp
  unfold centered raw weightedPrefix increment
  rw [avg_eq,←mul_assoc,hfac]
  simp only [Fin.isLt,if_true,sub_mul,sum_sub_distrib]
  rw [←mul_sum]
  simp only [div_eq_mul_inv,one_mul, mul_sub]
  simp_rw [mul_assoc,←mul_sum]
  ring_nf
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

end DRSelection.ThresholdLimit
