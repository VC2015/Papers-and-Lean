import ExtremalQR.TailQuantiles
import ExtremalQR.RegressionNormalization
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Population coefficient centering in (4.10)–(4.11), for an arbitrary
sequence of levels with T τ tending to k. Full design rank transfers the
fitted-value limits to a coefficient-vector limit. -/
open Filter Set
open scoped Topology
namespace ExtremalQR.Extreme
open Classification Inversion TailQuantiles
noncomputable section

/-- The corrected condition on the extreme order implies that the levels
eventually lie in every right neighborhood of zero. Thus the model's
small-level conditional quantile identity applies at the levels used here. -/
theorem extreme_levels_small (τ : ℕ → ℝ) {k : ℝ} (hk : 0 < k)
    (rank : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 k)) :
    Tendsto τ atTop (𝓝[>] 0) := by
  have invn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply (show Tendsto (fun n : ℕ => (n:ℝ)*τ n*(n:ℝ)⁻¹) atTop (𝓝 0) by simpa using rank.mul invn).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [mul_comm (n:ℝ),mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),mul_one]
  · exact (rank.eventually_const_lt hk).mono fun n hn => pos_of_mul_pos_right hn (Nat.cast_nonneg n)

theorem population_center_exists {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : E →ₗ[ℝ] (D → ℝ)) (rank : Function.Injective X)
    (one : E) (intercept : ∀ x, X one x = 1) {e : Endpoint} {F : ℝ → ℝ}
    (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (G : D → ℝ → ℝ) (K : D → ℝ) (pK : ∀ x, 0 < K x)
    (tail : ∀ x, Tendsto (fun z => G x z / F z) e.filter (𝓝 (K x)))
    (τ : ℕ → ℝ) (k : ℝ) (hk : 0 < k)
    (level : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 k))
    (β : ℕ → E) (βr : E)
    (cut : ∀ x, ∀ᶠ n in atTop, QuantileCut (G x) (τ n) (X (β n-βr) x))
    : ∃ η : E, (∀ x, X η x = A.shape (Real.log k-Real.log (K x))) ∧
      Tendsto (fun n => (A.scale (q n))⁻¹ • (β n-βr-A.center (q n) • one)) atTop (𝓝 η) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  apply Tails.coefficientLimit X rank atTop
  intro x
  let C := A.atQuantile r hp hq
  have cuts : ∀ᶠ n : ℕ in atTop, QuantileCut (G x) (((n:ℝ)*τ n)*((n:ℝ)⁻¹)) (X (β n-βr) x) := by
    filter_upwards [cut x,eventually_gt_atTop (0:ℕ)] with n hn pos
    rwa [mul_comm (n:ℝ),mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr pos.ne'),mul_one]
  have lim := C.multiple (pK x) hk (A.ratioAtQuantile r hp hq (tail x)) level cuts
  simpa only [Function.comp_apply,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,intercept,
    smul_eq_mul,mul_one,div_eq_inv_mul,C,Domain.atQuantile] using lim

theorem population_center_limit {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (X : E →ₗ[ℝ] (D → ℝ)) (rank : Function.Injective X)
    (one : E) (intercept : ∀ x, X one x = 1) {e : Endpoint} {F : ℝ → ℝ}
    (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (G : D → ℝ → ℝ) (K : D → ℝ) (pK : ∀ x, 0 < K x)
    (tail : ∀ x, Tendsto (fun z => G x z / F z) e.filter (𝓝 (K x)))
    (τ : ℕ → ℝ) (k : ℝ) (hk : 0 < k)
    (level : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 k))
    (β : ℕ → E) (βr η : E)
    (cut : ∀ x, ∀ᶠ n in atTop, QuantileCut (G x) (τ n) (X (β n-βr) x))
    (eta : ∀ x, X η x = A.shape (Real.log k-Real.log (K x))) :
    Tendsto (fun n => (A.scale (q n))⁻¹ • (β n-βr-A.center (q n) • one)) atTop (𝓝 η) := by
  obtain ⟨a,ha,lim⟩ := population_center_exists X rank one intercept A r q hq G K pK tail τ k hk level β βr cut
  have eq : a = η := rank (funext fun x => (ha x).trans (eta x).symm)
  exact eq ▸ lim

theorem population_eta_gumbel {E D : Type*} [AddCommGroup E] [Module ℝ E]
    (X : E →ₗ[ℝ] (D → ℝ)) (one c : E) (intercept : ∀ x, X one x = 1)
    (K : D → ℝ) (form : ∀ x, K x = Real.exp (-(X c x))) (k : ℝ) (x : D) :
    X (c + Real.log k • one) x = Real.log k-Real.log (K x) := by
  simp [form,intercept,add_comm]

theorem population_eta_power {E D : Type*} [AddCommGroup E] [Module ℝ E]
    (X : E →ₗ[ℝ] (D → ℝ)) (c : E) (ξ d k : ℝ) (hξ : ξ ≠ 0) (hk : 0 < k)
    (K : D → ℝ) (pos : ∀ x, 0 < X c x) (form : ∀ x, K x = (X c x) ^ (1/ξ)) (x : D) :
    X ((d*k^(-ξ)) • c) x = d*Real.exp (-ξ*(Real.log k-Real.log (K x))) := by
  rw [form,Real.log_rpow (pos x),Real.rpow_def_of_pos hk]
  rw [show -ξ*(Real.log k-1/ξ*Real.log (X c x)) = Real.log k*(-ξ)+Real.log (X c x) by field_simp; ring]
  simp [Real.exp_add,Real.exp_log (pos x),mul_assoc]

end
end ExtremalQR.Extreme
