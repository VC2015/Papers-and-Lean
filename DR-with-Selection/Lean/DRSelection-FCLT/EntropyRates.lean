import BracketEntropy
open Filter
open scoped Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
open DRSelection.FCLT.Brackets

abbrev Level (d k : ℕ) := Mesh d (2^k)

noncomputable def weight (k : ℕ) : ℝ := (1/2 : ℝ)^k

noncomputable def charge (d k : ℕ) : ℝ :=
  1 + Real.log (2 * Fintype.card (Level d k × Level d (k+1)) : ℝ) + k*Real.log 2

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity
theorem weight_succ (k : ℕ) : weight (k+1) = weight k / 2 := by unfold weight; rw [pow_succ]; ring
theorem weight_summable : Summable weight :=
  summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)

private theorem card_pos (d k : ℕ) : 0 < (Fintype.card (Level d k) : ℝ) := by
  rw [mesh_count]; positivity

private theorem log_card (d k : ℕ) :
    Real.log (Fintype.card (Level d k) : ℝ) ≤ ((k:ℝ)+1)*(((d:ℝ)+2)*Real.log 2) := by
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h1 : (2:ℝ)^k+1 ≤ 2^(k+1) := by rw [pow_succ]; linarith
  have hsq : (2:ℝ)^(2*k)+1 ≤ 2^(2*(k+1)) := by
    rw [show 2*(k+1) = 2*k+2 by omega,pow_add]
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*k)]
  have hcard : (Fintype.card (Level d k) : ℝ) ≤ (2:ℝ)^((k+1)*(d+2)) := by
    simp only [mesh_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [← pow_mul, mul_comm k 2]
    have hb := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 d) hsq (by positivity) (by positivity)
    convert hb using 1
    rw [← pow_mul, ← pow_add]
    ring_nf
  have h := Real.log_le_log (card_pos d k) hcard
  rw [Real.log_pow] at h
  push_cast at h
  linarith

theorem charge_nonneg (d k : ℕ) : 0 ≤ charge d k := by
  have gc : 0 < Fintype.card (Level d k × Level d (k+1)) := Fintype.card_pos
  have one : (1:ℝ) ≤ Fintype.card (Level d k × Level d (k+1)) := by exact_mod_cast gc
  have ln : 0 ≤ Real.log (2*Fintype.card (Level d k × Level d (k+1)) : ℝ) :=
    Real.log_nonneg (by linarith)
  unfold charge
  positivity

/-- The total edge failure allowance at level k is 2⁻ᵏ after taking the
union over all pairs of consecutive grid points. -/
theorem edge_allocation (d k : ℕ) :
    2*Real.exp (1/2-charge d k) ≤ weight k / Fintype.card (Level d k × Level d (k+1)) := by
  let c : ℝ := Fintype.card (Level d k × Level d (k+1))
  have hc : 0 < c := by dsimp [c]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Level d k × Level d (k+1)))
  have sub : 1/2-charge d k ≤ -(Real.log (2*c)) - k*Real.log 2 := by unfold charge; dsimp [c]; linarith
  calc
    _ ≤ 2*Real.exp (-(Real.log (2*c)) - k*Real.log 2) := by gcongr
    _ = _ := by
      rw [Real.exp_sub,Real.exp_neg,Real.exp_log (by positivity),Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ) < 2)]
      change 2*((2*c)⁻¹/2^k) = (1/2:ℝ)^k/c
      rw [div_pow,one_pow]
      field_simp; ring

/-- The probability charges grow at most linearly in k, while the
empirical-metric mesh shrinks geometrically. -/
theorem rate_summable (d : ℕ) : Summable (fun k => weight k * charge d k) := by
  let C := (((d:ℝ)+2)*Real.log 2 + Real.log 2 + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkgeom : Summable (fun k : ℕ => (k:ℝ)*weight k) := by
    simpa [weight] using (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1/2:ℝ)‖ < 1))
  have rhs : Summable (fun k : ℕ => ((k:ℝ)*weight k+2*weight k)*(2*C)) :=
    (hkgeom.add (weight_summable.mul_left 2)).mul_right _
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_pos _).le (charge_nonneg d k)) _ rhs
  intro k
  have a := log_card d k
  have b := log_card d (k+1)
  have bpos := card_pos d (k+1)
  have apos := card_pos d k
  have cn : 0 ≤ ((d:ℝ)+2)*Real.log 2 := by positivity
  have h : charge d k ≤ ((k:ℝ)+2)*(2*C) := by
    unfold charge C
    rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by norm_num) (mul_pos apos bpos).ne',
      Real.log_mul apos.ne' bpos.ne']
    push_cast at b
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) cn,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  calc
    _ ≤ weight k * (((k:ℝ)+2)*(2*C)) := mul_le_mul_of_nonneg_left h (weight_pos _).le
    _ = _ := by ring

end DRSelection.FCLT.Chaining
