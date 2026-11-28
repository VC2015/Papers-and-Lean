import ExtremalQR.VoidPatterns

/-! Replacing a cell count by its occupancy loses one unit for each point
after the first. The expected loss equals the cell mean minus its probability
of being occupied. For Poisson cells this error is second order in their means. -/

open MeasureTheory Filter Set
open scoped Topology
namespace ExtremalQR.PointProcess

/-- Record one point in every occupied cell. Here the subset indexes empty cells. -/
noncomputable def occupied {ι : Type*} (s : Finset ι) (i : ι) : ℕ := by
  classical
  exact if i ∈ s then 0 else 1

private theorem occupied_count {ι Ω : Type*} [Fintype ι] (C : Ω → ι → ℕ) (w : Ω) (i : ι) :
    occupied (voidSet (fun j => {v | C v j = 0}) w) i = min (C w i) 1 := by
  classical
  by_cases h : C w i = 0
  · simp [occupied, voidSet, h]
  · simp [occupied, voidSet, h, Nat.one_le_iff_ne_zero.mpr h]

/-- A bounded function of the counts changes by at most twice its bound times
the expected number of excess points. This estimate also applies to every
function of counts formed by aggregating the cells. -/
theorem count_occupancy_error {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Ω → ι → ℕ)
    (mc : ∀ i, Measurable (fun w => C w i))
    (ic : ∀ i, Integrable (fun w => (C w i : ℝ)) P)
    (f : (ι → ℕ) → ℝ) (M : ℝ) (bound : ∀ a, |f a| ≤ M) :
    |(∫ w, f (C w) ∂P) - ∫ w, f (occupied (voidSet (fun i => {v | C v i = 0}) w)) ∂P| ≤
      (2*M) * ∑ i, ((∫ w, (C w i : ℝ) ∂P) - (1 - P.real {w | C w i = 0})) := by
  classical
  let occ := fun w i => min (C w i) 1
  let loss := fun w i => (C w i : ℝ) - (occ w i : ℝ)
  have moc (i) : Measurable (fun w => occ w i) := (mc i).min measurable_const
  have m0 i : MeasurableSet {w | C w i = 0} := (mc i) (measurableSet_singleton 0)
  have unit (w i) : (occ w i : ℝ) = ({v | C v i = 0}ᶜ : Set Ω).indicator (fun _ => (1:ℝ)) w := by
    by_cases hz : C w i = 0
    · simp [occ, hz, Set.indicator_apply]
    · simp [occ, hz, Nat.one_le_iff_ne_zero.mpr hz, Set.indicator_apply]
  have ioc (i) : Integrable (fun w => (occ w i : ℝ)) P := by
    simp_rw [unit]
    exact (integrable_const _).indicator (m0 i).compl
  have lossIntegral (i) : (∫ w, loss w i ∂P) = (∫ w, (C w i : ℝ) ∂P) - (1 - P.real {w | C w i = 0}) := by
    dsimp only [loss]
    rw [integral_sub (ic i) (ioc i)]
    simp only [unit, integral_indicator_const _ (m0 i).compl,
      smul_eq_mul, mul_one, measureReal_compl (m0 i), measureReal_univ_eq_one]
  have nonneg (w i) : 0 ≤ loss w i := sub_nonneg.mpr (by exact_mod_cast min_le_left (C w i) 1)
  have mM : 0 ≤ M := (abs_nonneg _).trans (bound fun _ => 0)
  have fint {g : Ω → ι → ℕ} (mg : ∀ i, Measurable (fun w => g w i)) : Integrable (fun w => f (g w)) P :=
    (integrable_const M).mono' ((measurable_of_countable f).comp (measurable_pi_lambda _ mg)).aestronglyMeasurable
      (ae_of_all _ fun w => bound _)
  have hI := (fint mc).sub (fint moc)
  have hL (i) : Integrable (fun w => loss w i) P := (ic i).sub (ioc i)
  have hsum := integrable_finset_sum Finset.univ (fun i _ => hL i)
  have point (w) : |f (C w)-f (occ w)| ≤ (2*M)*∑ i, loss w i := by
    by_cases eq : C w = occ w
    · rw [eq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => nonneg w i)
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
      have gap : 1 ≤ loss w i := by
        change 1 ≤ (C w i : ℝ) - (min (C w i) 1 : ℕ)
        have hnat : min (C w i) 1 < C w i := lt_of_le_of_ne (min_le_left _ _) (Ne.symm hi)
        apply (le_sub_iff_add_le').mpr
        exact_mod_cast hnat
      have htotal := gap.trans (Finset.single_le_sum (fun j _ => nonneg w j) (Finset.mem_univ i))
      exact (abs_sub _ _).trans ((add_le_add (bound _) (bound _)).trans (by
        nlinarith [mul_le_mul_of_nonneg_left htotal (show 0≤2*M by positivity)]))
  have heq (w) : occupied (voidSet (fun i => {v | C v i = 0}) w) = occ w := funext (occupied_count C w)
  simp_rw [heq, ← lossIntegral]
  rw [← integral_finset_sum _ (fun i _ => hL i), ← integral_const_mul,
    ← integral_sub (fint mc) (fint moc)]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hI.norm (hsum.const_mul _) point)

/-- Poisson mean minus occupancy is at most half the squared mean. -/
theorem poisson_cell_loss {a : ℝ} (ha : 0 ≤ a) : a - (1 - Real.exp (-a)) ≤ a^2/2 := by
  have first : ∀ x ∈ Set.Ici (0:ℝ), 0 ≤ Real.exp (-x) - 1 + x := by
    intro x _
    linarith [Real.add_one_le_exp (-x)]
  let g := fun x : ℝ => x^2/2 - x + 1 - Real.exp (-x)
  have deriv (x : ℝ) : HasDerivAt g (Real.exp (-x) - 1 + x) x := by
    convert (((((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_id x)).add_const 1).sub
      ((hasDerivAt_id x).neg.exp)) using 1
    simp [g]
    ring
  have mono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (fun x _ => (deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx => (deriv x).deriv ▸ first x (interior_subset hx))
  have h := mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  dsimp [g] at h
  rw [neg_zero,Real.exp_zero] at h
  linarith

end ExtremalQR.PointProcess
