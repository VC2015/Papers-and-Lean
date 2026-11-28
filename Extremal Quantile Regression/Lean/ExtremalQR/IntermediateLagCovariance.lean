import ExtremalQR.MixingVisits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-! The dependent part of Theorem 5.1 uses (9.67) together with
polynomial strong mixing. At a fixed lag the joint-hit bound gives
O(p²). At long lags the mixing bound supplies a summable majorant
after division by p, exactly when the exponent is larger than two. -/
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

theorem rare_lag_sum {p : ℕ → ℝ} (small : Tendsto p atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < p n) (a : ℕ → ℕ → ℝ) (C M φ : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (pair : ∀ᶠ n in atTop, ∀ s : ℕ, 0 < s → |a n s| ≤ C*(p n)^2)
    (mix : ∀ᶠ n in atTop, ∀ s : ℕ, 0 < s → |a n s| ≤ M*(s:ℝ)^(-φ)) :
    Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n s|)/p n) atTop (𝓝 0) := by
  classical
  let f (n s : ℕ) := if s ∈ Finset.Ico 1 n then |a n s|/p n else 0
  let B (s : ℕ) := Real.sqrt (C*M)*(s:ℝ)^(-φ/2)
  have sumB : Summable B := (Real.summable_nat_rpow.mpr (show -φ/2 < -1 by linarith)).mul_left _
  have close (s : ℕ) : Tendsto (fun n => f n s) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => C*p n) atTop (𝓝 0) by simpa using small.const_mul C)
    · filter_upwards [hp] with n hn
      dsimp [f]; split <;> positivity
    · filter_upwards [hp,pair] with n hn hb
      dsimp [f]; split
      next h => exact (div_le_iff₀ hn).mpr (by simpa [pow_two,mul_assoc] using hb s (Finset.mem_Ico.mp h).1)
      next => positivity
  have bound : ∀ᶠ n in atTop, ∀ s, ‖f n s‖ ≤ B s := by
    filter_upwards [hp,pair,mix] with n hn hb hm
    intro s
    have powpos := Real.rpow_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s) (-φ/2)
    have bpos : 0 ≤ B s := mul_nonneg (Real.sqrt_nonneg _) powpos
    by_cases h : s ∈ Finset.Ico 1 n
    · simp only [f,if_pos h,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (abs_nonneg _) hn.le),div_le_iff₀ hn]
      have hs := (Finset.mem_Ico.mp h).1
      have sq := mul_le_mul (hb s hs) (hm s hs) (abs_nonneg _) (mul_nonneg hC (sq_nonneg _))
      have pow : ((s:ℝ)^(-φ/2))^2 = (s:ℝ)^(-φ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg s)]
        congr 1
        push_cast; ring
      have identity : (B s*p n)^2 = (C*p n^2)*(M*(s:ℝ)^(-φ)) := by
        simp only [B,mul_pow,Real.sq_sqrt (mul_nonneg hC hM),pow]; ring
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg bpos hn.le)).mp
      simpa only [identity,pow_two] using sq
    · simpa only [f,if_neg h,norm_zero] using bpos
  have lim := tendsto_tsum_of_dominated_convergence sumB close bound
  have eq (n) : (∑' s, f n s) = (∑ s ∈ Finset.Ico 1 n, |a n s|)/p n := by
    rw [tsum_eq_sum (s := Finset.Ico 1 n) (fun s hs => if_neg hs),Finset.sum_div]
    exact Finset.sum_congr rfl fun s hs => if_pos hs
  simpa only [eq,tsum_zero] using lim

/-- Along any starting indices, the absolute off-diagonal lag contribution
of the actual threshold-hit indicators is negligible at the single-hit
variance scale. The row event can be the residual threshold in (9.67). -/
theorem stationary_threshold_lag_sum {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) (Z : ℕ → Ω → E)
    (marg : ∀ i, MeasurePreserving (Z i) P ν) (B : ℕ → Set E) (mb : ∀ n, MeasurableSet (B n))
    (p : ℕ → ℝ) (prob : ∀ n, ν.real (B n) = p n) (small : Tendsto p atTop (𝓝 0))
    (pos : ∀ᶠ n in atTop, 0 < p n) (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V) - P.real U * P.real V| ≤ M*(s:ℝ)^(-φ))
    (start : ℕ → ℕ) :
    let A := fun n t => Z t ⁻¹' B n
    (∀ᶠ n in atTop, ∀ t s : ℕ, 0 < s → P.real (A n t ∩ A n (t+s)) ≤ C*(p n)^2) →
    Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n,
      |P.real (A n (start n) ∩ A n (start n+s)) - (p n)^2|)/p n) atTop (𝓝 0) := by
  intro A joint
  have mass n t : P.real (A n t) = p n :=
    (congrArg ENNReal.toReal ((marg t).measure_preimage (mb n).nullMeasurableSet)).trans (prob n)
  apply rare_lag_sum small pos _ (C+1) M φ (by positivity) hM rate
  · filter_upwards [joint] with n hn
    intro s hs
    rw [abs_le]
    constructor <;> nlinarith [hn (start n) s hs, measureReal_nonneg (μ := P) (s := A n (start n) ∩ A n (start n+s)),
      sq_nonneg (p n),mul_nonneg hC (sq_nonneg (p n))]
  · exact .of_forall fun n s hs => by
      have h := mix (start n) s hs _ (field_hit Z (I := Iic (start n)) (show start n ≤ start n from le_rfl) (mb n))
        _ (field_hit Z (I := Ici (start n+s)) (show start n+s ≤ start n+s from le_rfl) (mb n))
      change |P.real (A n (start n) ∩ A n (start n+s)) - P.real (A n (start n)) * P.real (A n (start n+s))| ≤ _ at h
      simpa only [mass,pow_two] using h
end
end ExtremalQR.PointProcess
