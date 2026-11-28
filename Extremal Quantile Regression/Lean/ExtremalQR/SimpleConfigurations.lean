import ExtremalQR.SimpleCountGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section
/-- The loss when counts are replaced by occupancies in a finite window. -/
def excess {I : Type*} [Fintype I] (n : I → ℕ) : ℝ :=
  ∑ i, ((n i : ℝ) - (min (n i) 1 : ℕ))

theorem integral_excess {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Ω → I → ℕ) (mc : ∀ i, Measurable fun w => C w i) (ic : ∀ i, Integrable (fun w => (C w i : ℝ)) P) :
    (∫ w, excess (C w) ∂P) = ∑ i, ((∫ w, (C w i : ℝ) ∂P) - (1-P.real {w | C w i = 0})) := by
  classical
  let A i := {w | C w i = 0}
  have ma i : MeasurableSet (A i) := (mc i) (measurableSet_singleton 0)
  have eq (w i) : ((min (C w i) 1 : ℕ) : ℝ) = (A i)ᶜ.indicator (fun _ => (1:ℝ)) w := by
    by_cases h : C w i = 0
    · simp [A,h,indicator_apply]
    · simp [A,h,indicator_apply,Nat.one_le_iff_ne_zero.mpr h]
  simp only [excess,eq]
  have hi (i) : Integrable (fun w => (C w i : ℝ) - (A i)ᶜ.indicator (fun _ => (1:ℝ)) w) P :=
    (ic i).sub ((integrable_const _).indicator (ma i).compl)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (ic i) ((integrable_const _).indicator (ma i).compl),integral_indicator_const _ (ma i).compl,
    measureReal_compl (ma i),measureReal_univ_eq_one,smul_eq_mul,mul_one]

/-- A finite simple configuration has at most one point in each cell
eventually, for any sequence of partitions separating distinct points. -/
theorem simple_window_separates {E : Type*} {I : ℕ → Type*} (S : Finset E)
    (cell : (n : ℕ) → E → I n)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ᶠ n in atTop, cell n x ≠ cell n y) :
    ∀ᶠ n in atTop, Set.InjOn (cell n) S := by
  classical
  have pair (x : S) (y : S) : ∀ᶠ n in atTop, cell n x = cell n y → (x:E) = y := by
    by_cases eq : (x:E) = y
    · exact Eventually.of_forall fun _ _ => eq
    · exact (sep _ x.2 _ y.2 eq).mono fun _ h h' => (h h').elim
  filter_upwards [eventually_all.mpr fun x : S => eventually_all.mpr fun y : S => pair x y] with n hn
  exact fun x hx y hy => hn ⟨x,hx⟩ ⟨y,hy⟩

/-- Under a simple target, integrability of the window count suffices for
the expected discrepancy between counts and occupancies to vanish. The
target may have fixed atoms and its cells may have dependent counts. -/
theorem expected_excess_vanishes {E Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : Ω → Finset E) (size : Integrable (fun w => ((S w).card : ℝ)) P)
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] (cell : (n : ℕ) → E → I n)
    (sep : ∀ x y, x ≠ y → ∀ᶠ n in atTop, cell n x ≠ cell n y)
    (C : (n : ℕ) → Ω → I n → ℕ) (mc : ∀ n i, Measurable (fun w => C n w i))
    (counts : ∀ᵐ w ∂P, ∀ n i, C n w i = ((S w).filter (fun x => cell n x = i)).card) :
    Tendsto (fun n => ∫ w, excess (C n w) ∂P) atTop (𝓝 0) := by
  classical
  have meas n : Measurable (fun w => excess (C n w)) := by
    apply Finset.measurable_sum
    exact fun i _ => ((measurable_of_countable (fun z : ℕ => (z:ℝ))).comp (mc n i)).sub
      ((measurable_of_countable (fun z : ℕ => ((min z 1 : ℕ):ℝ))).comp (mc n i))
  have bound n : ∀ᵐ w ∂P, ‖excess (C n w)‖ ≤ ((S w).card : ℝ) := by
    filter_upwards [counts] with w hw
    have nonneg : 0 ≤ excess (C n w) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (by exact_mod_cast min_le_left (C n w i) 1)
    rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
    calc
      _ ≤ ∑ i, (C n w i : ℝ) := Finset.sum_le_sum fun i _ => sub_le_self _ (Nat.cast_nonneg _)
      _ = _ := by
        simp only [hw,← Nat.cast_sum]
        exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter (s := S w) (t := Finset.univ) (cell n) |>.trans (by simp)
  have lim : ∀ᵐ w ∂P, Tendsto (fun n => excess (C n w)) atTop (𝓝 0) := by
    filter_upwards [counts] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [simple_window_separates (S w) cell (fun x _ y _ => sep x y)] with n hn
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro i _
    have small : C n w i ≤ 1 := by
      rw [hw,Finset.card_le_one]
      intro x hx y hy
      obtain ⟨hx,hi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,hj⟩ := Finset.mem_filter.mp hy
      exact hn hx hy (hi.trans hj.symm)
    simp [min_eq_left small]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun w => ((S w).card:ℝ))
    (fun n => (meas n).aestronglyMeasurable) size bound lim
end
end ExtremalQR.PointProcess
