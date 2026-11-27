import DonskerOuterTails
import DonskerBlockPadding

/-! Ordinary canonical grid tails give integrable covers of unweighted
partial sums even for classes without a common envelope. The short initial
prefixes only need integrable covers; for long prefixes the normalized
expected cover can be made arbitrarily small. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

theorem exists_prefix_mean_covers_general (P : Measure S) [IsProbabilityMeasure P]
    (R : ℕ → S → E)
    (tails : ∀ δ η : ℝ, 0 < δ → 0 < η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      (Measure.pi (fun _ : Fin n => P)).real {x | δ < ‖∑ i, R m (x i)‖ / Real.sqrt n} < η) :
    ∃ M : (m n : ℕ) → (Fin n → S) → ℝ, (∀ m n, Measurable (M m n)) ∧
      (∀ᶠ m in atTop, ∀ n, Integrable (M m n) (Measure.pi (fun _ => P)) ∧
        ∀ᵐ x ∂Measure.pi (fun _ => P), ‖∑ i, R m (x i)‖ ≤ M m n x) ∧
      ∀ ε > 0, ∀ᶠ m in atTop, ∀ᶠ n in atTop, (∫ x, M m n x ∂(Measure.pi (fun _ => P))) / Real.sqrt n < ε := by
  let ν := fun n => Measure.pi (fun _ : Fin n => P)
  let X := fun (m n : ℕ) (x : Fin n → S) => ‖∑ i, R m (x i)‖
  let M := fun m n x => if n=0 then 0 else tailCover (ν n) (X m n) x
  have q := ordinary_quantiles_from_grid_tails P R (by
    intro δ η hd he
    filter_upwards [tails δ η hd he] with m hm
    filter_upwards [hm,eventually_gt_atTop (0:ℕ)] with n hn hp
    have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
    simpa only [sumTail,lt_div_iff₀ hs] using hn)
  have extract (m n : ℕ) (hn : 0<n) (T : ℝ) (hT : 0<T)
      (tail : ∀ j : ℕ, sumTail P (R m) n (T*Real.sqrt n*2^j) ≤ (1/4:ℝ)^j) :
      Integrable (M m n) (ν n) ∧ (∀ᵐ x ∂ν n, X m n x ≤ M m n x) ∧
      (∫ x, M m n x ∂ν n)/Real.sqrt n ≤ 3*T := by
    have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
    obtain ⟨_,iM,hM,E⟩ := dyadic_majorant (ν n) (X m n) (T*Real.sqrt n) (mul_pos hT hs) tail
    simp only [M,if_neg hn.ne',id_eq]
    refine ⟨iM,hM,(div_le_iff₀ hs).mpr ?_⟩
    linarith
  refine ⟨M,?_,?_,?_⟩
  · intro m n
    by_cases h : n=0
    · simpa only [M,if_pos h] using (measurable_const (a:=(0:ℝ)))
    · simpa only [M,if_neg h] using (measurable_upperLevels (ν n) (X m n)).ennreal_toReal
  · filter_upwards [q 1 zero_lt_one] with m hm
    obtain ⟨N,hN⟩ := hm
    intro n
    cases n with
    | zero =>
      exact ⟨by simpa only [M,if_pos rfl] using (integrable_const (μ:=ν 0) (0:ℝ)),
        ae_of_all _ fun x => by simp [M]⟩
    | succ n =>
      obtain ⟨T,hT,_,h⟩ := hN (n+1) (Nat.succ_pos n)
      have hx := extract m (n+1) (Nat.succ_pos n) T hT h
      exact ⟨hx.1,hx.2.1⟩
  · intro ε hε
    filter_upwards [q (ε/4) (by positivity)] with m hm
    obtain ⟨N,hN⟩ := hm
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hp
    obtain ⟨T,hT,hscale,tail⟩ := hN n hp
    exact (extract m n hp T hT tail).2.2.trans_lt (by linarith [hscale hn])

end DRSelection.DonskerMultiplier
