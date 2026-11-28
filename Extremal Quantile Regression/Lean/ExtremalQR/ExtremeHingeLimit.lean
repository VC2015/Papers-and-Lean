import ExtremalQR.ExtremeEpiArgmin
import ExtremalQR.Tightness

/-! In (4.9), each hinge is nonnegative. Along a realization on which fixed
limit atoms have matching sample atoms, their finite sums yield the full
epi lower bound, even when the infinite objective is infinite at the limit. -/
open Filter Set
open scoped Topology
namespace ExtremalQR.Extreme

/-- A matched enumeration of the marked observations gives the lower bound
along every convergent coefficient sequence. The scalar functions `drift`
already include the rank and sample mean. Only finitely many marks are used
in each comparison, so a diverging sum on the type 2 boundary is allowed. -/
theorem hinge_epi_lower {E : Type*} [TopologicalSpace E]
    (N : ℕ → ℕ) (size : Tendsto N atTop atTop)
    (drift : ℕ → E → ℝ) (k : ℝ) (m : E → ℝ)
    (a : ℕ → ℕ → E → ℝ) (j : ℕ → ℕ → ℝ) (A : ℕ → E → ℝ) (J : ℕ → ℝ)
    (φ : ℕ → ℕ) (increase : StrictMono φ) (u : ℕ → E) (z : E)
    (hd : Tendsto (fun t => drift (φ t) (u t)) atTop (𝓝 (-k * m z)))
    (ha : ∀ i, Tendsto (fun t => a (φ t) i (u t)) atTop (𝓝 (A i z)))
    (hj : ∀ i, Tendsto (fun t => j (φ t) i) atTop (𝓝 (J i))) :
    Tightness.criterion m A J k z ≤ liminf (fun t =>
      ((drift (φ t) (u t) + ∑ i ∈ Finset.range (N (φ t)), hinge (j (φ t) i) (a (φ t) i (u t)) : ℝ) : EReal)) atTop := by
  classical
  apply iSup_le
  intro s
  let part := fun t => drift (φ t) (u t) + ∑ i ∈ s, hinge (j (φ t) i) (a (φ t) i (u t))
  have converge : Tendsto part atTop (𝓝 (Tightness.partialCriterion m A J k s z)) :=
    hd.add (tendsto_finset_sum _ fun i _ => ((ha i).sub (hj i)).max tendsto_const_nhds)
  have within : ∀ᶠ t in atTop, ∀ i ∈ s, i < N (φ t) := by
    rw [Filter.eventually_all_finset]
    exact fun i _ => (size.comp increase.tendsto_atTop).eventually_gt_atTop i
  have cmp : ∀ᶠ t in atTop, (part t : EReal) ≤
      ((drift (φ t) (u t) + ∑ i ∈ Finset.range (N (φ t)), hinge (j (φ t) i) (a (φ t) i (u t)) : ℝ) : EReal) := by
    filter_upwards [within] with t ht
    apply EReal.coe_le_coe_iff.mpr
    exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (ht i hi)) (fun _ _ _ => le_max_right _ _)) _
  exact ((EReal.tendsto_coe.mpr converge).liminf_eq).ge.trans (liminf_le_liminf cmp)

/-- At a boundary minimizer the test integrals are available at interior
points. Given a sequence of such points approaching the minimizer with the
correct limiting values, choose the index slowly enough that the empirical
objectives recover the same value along the full sequence of sample sizes. -/
theorem recovery_of_interior {E : Type*} [TopologicalSpace E] (q : ℕ → E → ℝ)
    (anchor : ℕ → E) (v : ℕ → ℝ) (c : E) (b : ℝ)
    (positions : Tendsto anchor atTop (𝓝 c)) (heights : Tendsto v atTop (𝓝 b))
    (tests : ∀ j, Tendsto (fun n => q n (anchor j)) atTop (𝓝 (v j))) :
    ∃ base : ℕ → E, Tendsto base atTop (𝓝 c) ∧
      Tendsto (fun n => (q n (base n) : EReal)) atTop (𝓝 (b : EReal)) := by
  classical
  let tol := fun j : ℕ => ((j:ℝ) + 1)⁻¹
  let good := fun n j => dist (q n (anchor j)) (v j) < tol j
  have fixed (j) : ∀ᶠ n in atTop, good n j :=
    Metric.tendsto_nhds.mp (tests j) _ (inv_pos.mpr (by positivity))
  let index := fun n => Nat.findGreatest (good n) n
  have grows : Tendsto index atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, fixed j] with n hj hg
    exact Nat.le_findGreatest hj hg
  have valid : ∀ᶠ n in atTop, good n (index n) :=
    (fixed 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  have vanishes : Tendsto tol atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨anchor ∘ index, positions.comp grows, EReal.tendsto_coe.mpr ?_⟩
  have error : Tendsto (fun n => q n (anchor (index n)) - v (index n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [valid, (vanishes.comp grows).eventually_lt_const he] with n hn hε
    simpa only [Real.dist_eq, sub_zero] using lt_trans hn hε
  simpa using error.add (heights.comp grows)

end ExtremalQR.Extreme
