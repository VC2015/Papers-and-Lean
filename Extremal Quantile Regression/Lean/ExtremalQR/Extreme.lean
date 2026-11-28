import Mathlib

/-!
The criterion in Theorem 4.1 has two features that can be checked before
taking limits. Subtracting a function of the sample alone leaves its
minimizers unchanged. Subtracting the hinge at the fixed threshold also
keeps each summand bounded as the normalized observation tends to minus
infinity. These facts underlie (9.23)–(9.36).

The final lemmas isolate the deterministic localization argument of
Section 9.8. They apply to a convex sublevel set and allow the criterion
to take extended-real values.
-/

namespace ExtremalQR.Extreme

noncomputable section

/-- The asymmetric absolute loss of (2.4), including its value at zero. -/
def checkLoss (τ r : ℝ) : ℝ :=
  (τ - if r ≤ 0 then 1 else 0) * r

/-- The hinge contributed by a point with normalized response `u` when
the fitted value is `v`. -/
def hinge (u v : ℝ) : ℝ := max (v - u) 0

/-- Subtract the hinge at the fixed threshold `-δ`, as in (9.27). -/
def cutHinge (δ u v : ℝ) : ℝ := hinge u v - hinge u (-δ)

theorem checkLoss_split (τ u v : ℝ) :
    checkLoss τ (u - v) = τ * u - τ * v + hinge u v := by
  by_cases h : u ≤ v
  · simp [checkLoss, hinge, sub_nonpos.mpr h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · have hp : ¬ u - v ≤ 0 := by linarith
    simp [checkLoss, hinge, hp, max_eq_right (by linarith : v - u ≤ 0)]
    ring

/-- Transformed loss in (9.23) and criterion in (9.26) differ by the
sample-dependent constant appearing in (9.25). Here `v i` may be any
linear predictor at a given coefficient vector. -/
theorem sample_rearrangement {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (τ δ : ℝ) :
    ∑ i ∈ s, checkLoss τ (u i - v i) =
      -(τ * ∑ i ∈ s, v i) + (∑ i ∈ s, cutHinge δ (u i) (v i)) +
        ∑ i ∈ s, (hinge (u i) (-δ) + τ * u i) := by
  simp_rw [checkLoss_split, cutHinge]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- For any finite, unsorted sample, an intercept-only regression
quantile of order strictly between zero and one observation is the
sample minimum. This gives the link to the first-order-statistic law. -/
theorem first_order_argmin {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → ℝ) (τ : ℝ) (hk₀ : 0 < τ * s.card) (hk₁ : τ * s.card < 1)
    {z : ℝ} (hz : z ≠ s.inf' hs u) :
    ∑ i ∈ s, checkLoss τ (u i - s.inf' hs u) < ∑ i ∈ s, checkLoss τ (u i - z) := by
  classical
  let m := s.inf' hs u
  obtain ⟨j, hj, hjm⟩ := s.exists_mem_eq_inf' hs u
  have hzero : ∑ i ∈ s, hinge (u i) m = 0 := Finset.sum_eq_zero (fun i hi => by
    have h : m ≤ u i := Finset.inf'_le _ hi
    simp [hinge, max_eq_right (sub_nonpos.mpr h)])
  have split_sum (x : ℝ) : ∑ i ∈ s, checkLoss τ (u i - x) =
      (∑ i ∈ s, τ * u i) - (τ * s.card) * x + ∑ i ∈ s, hinge (u i) x := by
    simp_rw [checkLoss_split]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  change (∑ i ∈ s, checkLoss τ (u i - m)) < _
  rw [split_sum, split_sum, hzero]
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hsum : 0 ≤ ∑ i ∈ s, hinge (u i) z :=
      Finset.sum_nonneg (fun i _ => le_max_right _ _)
    exact (by nlinarith [mul_neg_of_pos_of_neg hk₀ (show z - m < 0 by linarith)])
  · have hsingle : hinge (u j) z ≤ ∑ i ∈ s, hinge (u i) z :=
      Finset.single_le_sum (f := fun i => hinge (u i) z) (fun i _ => le_max_right _ _) hj
    have hbound : z - m ≤ ∑ i ∈ s, hinge (u i) z := by
      have heq : m = u j := hjm
      rw [heq]
      exact (le_max_left _ _).trans hsingle
    exact (by nlinarith [mul_pos (sub_pos.mpr hk₁) (show 0 < z - m by linarith)])

/-- At every rank, a minimizing intercept below the cutoff requires a
weak count bound. A strict count bound is sufficient. Keeping both
bounds covers integer ranks and permits any minimizing selection. -/
theorem optimizer_count_bounds {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (τ z x : ℝ) (hmin : ∀ y, (∑ i ∈ s, checkLoss τ (u i - z)) ≤
      ∑ i ∈ s, checkLoss τ (u i - y)) :
    (z ≤ x → τ*s.card ≤ ((s.filter (fun i => u i ≤ x)).card : ℝ)) ∧
      (τ*s.card < ((s.filter (fun i => u i ≤ x)).card : ℝ) → z ≤ x) := by
  classical
  let A := s.filter (fun i => u i ≤ x)
  let B := s.filter (fun i => x < u i)
  have hobj (y : ℝ) : ∑ i ∈ s, checkLoss τ (u i - y) =
      (∑ i ∈ s, τ*u i) - (τ * s.card)*y + ∑ i ∈ s, hinge (u i) y := by
    simp_rw [checkLoss_split]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hsum (w y d : ℝ) (h : ∀ i ∈ s, hinge (u i) w - hinge (u i) y ≤
      (if u i ≤ x then d else 0)) :
      (∑ i ∈ s, hinge (u i) w) - (∑ i ∈ s, hinge (u i) y) ≤ A.card*d := by
    have hh := Finset.sum_le_sum h
    simpa [A, ← Finset.sum_filter, Finset.sum_sub_distrib] using hh
  constructor
  · intro hz
    change τ*s.card ≤ (A.card : ℝ)
    by_contra! hc
    obtain ⟨y, hxy, hy⟩ : ∃ y, x < y ∧ ∀ i ∈ s, x < u i → y ≤ u i := by
      by_cases hne : B.Nonempty
      · obtain ⟨i, hi, hsmall⟩ := B.exists_min_image u hne
        exact ⟨u i, (Finset.mem_filter.mp hi).2, fun j hj hx => hsmall _ (Finset.mem_filter.mpr ⟨hj,hx⟩)⟩
      · exact ⟨x+1, by linarith, fun i hi hx => False.elim (hne ⟨i, Finset.mem_filter.mpr ⟨hi,hx⟩⟩)⟩
    have hyz : z < y := hz.trans_lt hxy
    have hd := hsum y z (y-z) (fun i hi => by
      by_cases hu : u i ≤ x
      · simp only [if_pos hu, hinge]
        rw [max_eq_left (by linarith : 0 ≤ y-u i)]
        linarith [le_max_left (z-u i) 0]
      · have h' := hy i hi (lt_of_not_ge hu)
        simp [hu, hinge, max_eq_right (sub_nonpos.mpr h'),
          max_eq_right (by linarith : z-u i ≤ 0)])
    have hf := hmin y
    rw [hobj, hobj] at hf
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hyz)]
  · intro hc
    by_cases hle : z ≤ x
    · exact hle
    have hxz : x < z := lt_of_not_ge hle
    exfalso
    change τ*s.card < (A.card : ℝ) at hc
    have hd := hsum x z (x-z) (fun i _ => by
      by_cases hu : u i ≤ x
      · simp only [if_pos hu, hinge, max_eq_left (sub_nonneg.mpr hu),
          max_eq_left (by linarith : 0 ≤ z-u i)]
        linarith
      · simp only [if_neg hu, hinge, max_eq_right (by linarith : x-u i ≤ 0)]
        linarith [le_max_right (z-u i) 0])
    have hf := hmin x
    rw [hobj, hobj] at hf
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hxz)]

/-- With an arbitrary unsorted sample, a minimizing intercept is below
a threshold exactly when at least `r+1` observations are below that
threshold. Ties are counted by the weak inequality, as required for the
CDF of the order statistic. -/
theorem optimizer_le_iff_count {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (τ : ℝ) (r : ℕ) (z x : ℝ) (hk₀ : (r : ℝ) < τ * s.card)
    (hk₁ : τ * s.card < (r : ℝ) + 1)
    (hmin : ∀ y, (∑ i ∈ s, checkLoss τ (u i - z)) ≤
      ∑ i ∈ s, checkLoss τ (u i - y)) :
    z ≤ x ↔ r + 1 ≤ (s.filter (fun i => u i ≤ x)).card := by
  have hb := optimizer_count_bounds s u τ z x hmin
  constructor
  · intro hz
    exact Nat.succ_le_of_lt (by exact_mod_cast lt_of_lt_of_le hk₀ (hb.1 hz))
  · intro hc
    apply hb.2
    exact hk₁.trans_le (by exact_mod_cast hc)

/-- An offset and a positive scale preserve the full set of minimizers. -/
theorem argmin_affine_iff {A : Type*} (f : A → ℝ) (c a : ℝ)
    (ha : 0 < a) (x : A) :
    (∀ y, a * f x + c ≤ a * f y + c) ↔ (∀ y, f x ≤ f y) := by
  simp only [add_le_add_iff_right, mul_le_mul_left ha]

/-- Below both breakpoints the centered hinge is constant, including the
quantity needed to extend it continuously to the left endpoint. -/
theorem cutHinge_left (δ u v : ℝ) (hv : u ≤ v) (hd : u ≤ -δ) :
    cutHinge δ u v = v + δ := by
  simp only [cutHinge, hinge, max_eq_left (sub_nonneg.mpr hv),
    max_eq_left (sub_nonneg.mpr hd)]
  ring

/-- Above both breakpoints the centered hinge vanishes. For type 2 this
gives a cutoff strictly below zero when both breakpoints are negative. -/
theorem cutHinge_right (δ u v : ℝ) (hv : v ≤ u) (hd : -δ ≤ u) :
    cutHinge δ u v = 0 := by
  simp [cutHinge, hinge, max_eq_right (sub_nonpos.mpr hv),
    max_eq_right (sub_nonpos.mpr hd)]

theorem cutHinge_continuous (δ : ℝ) :
    Continuous (fun p : ℝ × ℝ => cutHinge δ p.1 p.2) := by
  unfold cutHinge hinge
  fun_prop

/-- As a function of the regression coefficients, each centered hinge
is convex. The subtraction at the fixed cutoff is a constant in `z`. -/
theorem cutHinge_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E →ₗ[ℝ] ℝ) (δ u : ℝ) :
    ConvexOn ℝ Set.univ (fun z => cutHinge δ u (x z)) := by
  have h := ((x.convexOn (s := Set.univ) convex_univ).add_const (-u)).sup
    (convexOn_const (0 : ℝ) convex_univ)
  simpa only [cutHinge, hinge, Pi.sup_apply, sub_eq_add_neg]
    using h.add_const (-hinge u (-δ))

/-- Adding linear drift to the sample of centered hinges in (9.26)
preserves convexity on the whole coefficient space. -/
theorem sample_convex {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (d : E →ₗ[ℝ] ℝ) (x : ι → E →ₗ[ℝ] ℝ) (δ : ℝ) (u : ι → ℝ) :
    ConvexOn ℝ Set.univ (fun z => d z + ∑ i ∈ s, cutHinge δ (u i) (x i z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.convexOn (s := Set.univ) convex_univ
  | @insert i s hi ih =>
    have h := ih.add (cutHinge_convex (x i) δ (u i))
    change ConvexOn ℝ Set.univ (fun z => (d z + ∑ j ∈ s, cutHinge δ (u j) (x j z)) + cutHinge δ (u i) (x i z)) at h
    simpa [Finset.sum_insert hi, add_assoc, add_comm, add_left_comm] using h

/-- On the interval in (9.37), a predictor bounded below by `ε`
contributes at least `ε` to the criterion. -/
theorem cutHinge_type2_lower (δ u v ε : ℝ) (hleft : -δ ≤ u)
    (hright : u ≤ 0) (hv : ε ≤ v) : ε ≤ cutHinge δ u v := by
  unfold cutHinge hinge
  rw [max_eq_right (sub_nonpos.mpr hleft), sub_zero]
  exact le_trans (by linarith : ε ≤ v-u) (le_max_left _ _)

/-- For a joint set of quantiles, coordinatewise minimizers minimize the
sum of the criteria on the product space (Section 9.3, Part 4). -/
theorem product_minimizes {ι : Type*} [Fintype ι] {A : ι → Type*}
    (f : (i : ι) → A i → ℝ) (x : (i : ι) → A i)
    (h : ∀ i y, f i (x i) ≤ f i y) (y : (i : ι) → A i) :
    ∑ i, f i (x i) ≤ ∑ i, f i (y i) :=
  Finset.sum_le_sum fun i _ => h i (y i)

/-- The block minimizers are jointly unique whenever each component
criterion has a unique minimizer. -/
theorem product_unique {ι : Type*} [Fintype ι] {A : ι → Type*}
    (f : (i : ι) → A i → ℝ) (x : (i : ι) → A i)
    (h : ∀ i y, f i (x i) ≤ f i y)
    (hu : ∀ i y, f i y = f i (x i) → y = x i)
    (y : (i : ι) → A i) (hy : ∑ i, f i (y i) ≤ ∑ i, f i (x i)) :
    y = x := by
  classical
  funext j
  apply hu j
  apply le_antisymm _ (h j (y j))
  by_contra! hlt
  have hsum : ∑ i, f i (x i) < ∑ i, f i (y i) :=
    Finset.sum_lt_sum (fun i _ => h i (y i)) ⟨j, Finset.mem_univ _, hlt⟩
  exact (not_lt_of_ge hy) hsum

/-- In the intercept-only model the first `n` atoms give the criterion
in (4.12) with the infinite sum truncated after `n` terms. The order
statistic with paper rank `p+1` is `J p` in zero-based indexing. -/
def prefixCriterion (J : ℕ → ℝ) (k z : ℝ) (n : ℕ) : ℝ :=
  -k*z + ∑ i ∈ Finset.range n, hinge (J i) z

private theorem prefix_mono (J : ℕ → ℝ) (k z : ℝ) :
    Monotone (prefixCriterion J k z) := by
  intro n m h
  unfold prefixCriterion
  apply add_le_add_left
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => le_max_right _ _)

private theorem prefix_at_order_stat (J : ℕ → ℝ) (hJ : Monotone J)
    (k : ℝ) (p n : ℕ) (hn : p ≤ n) :
    prefixCriterion J k (J p) n = prefixCriterion J k (J p) p := by
  unfold prefixCriterion
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro i _ hi
  have hpi : p ≤ i := by simpa using hi
  simp [hinge, max_eq_right (sub_nonpos.mpr (hJ hpi))]

/-- For any `z` different from the designated order statistic, moving
to `z` increases the finite criterion. The two strict inequalities on
`k` are the noninteger rank condition in Remark 4.6. Ties among the
observations are allowed. -/
theorem order_stat_strict_min (J : ℕ → ℝ) (hJ : Monotone J)
    (k : ℝ) (p n : ℕ) (hn : p < n) (hk₀ : (p : ℝ) < k)
    (hk₁ : k < (p : ℝ) + 1) {z : ℝ} (hz : z ≠ J p) :
    prefixCriterion J k (J p) n < prefixCriterion J k z n := by
  have hpre :
      (p : ℝ) * (z - J p) + ∑ i ∈ Finset.range p, hinge (J i) (J p) ≤
        ∑ i ∈ Finset.range p, hinge (J i) z := by
    have hsum := Finset.sum_le_sum (s := Finset.range p)
      (f := fun i => (z-J p) + hinge (J i) (J p))
      (g := fun i => hinge (J i) z) (fun i hi => by
        have h : J i ≤ J p := hJ (Nat.le_of_lt (Finset.mem_range.mp hi))
        simp only [hinge, max_eq_left (sub_nonneg.mpr h)]
        linarith [le_max_left (z - J i) 0])
    simpa [Finset.sum_add_distrib, mul_sub] using hsum
  rw [prefix_at_order_stat J hJ k p n hn.le]
  refine lt_of_lt_of_le ?_ (prefix_mono J k z (Nat.succ_le_of_lt hn))
  unfold prefixCriterion
  rw [Finset.sum_range_succ]
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hk₀) (sub_neg.mpr hlt)
    rw [show hinge (J p) z = 0 by simp [hinge, max_eq_right (sub_nonpos.mpr hlt.le)]]
    linarith
  · have hm := mul_pos (sub_pos.mpr hk₁) (sub_pos.mpr hgt)
    rw [show hinge (J p) z = z - J p by simp [hinge, max_eq_left (sub_nonneg.mpr hgt.le)]]
    linarith

/-- Supremum of the finite criteria, permitting divergence to infinity
when the points accumulate at the boundary of the type-2 domain. -/
def infiniteCriterion (J : ℕ → ℝ) (k z : ℝ) : EReal :=
  ⨆ n, ((prefixCriterion J k z n : ℝ) : EReal)

/-- The infinite sum in (4.12) is finite at the order statistic and
agrees there with the prefix ending just before that observation. -/
theorem infinite_at_order_stat (J : ℕ → ℝ) (hJ : Monotone J)
    (k : ℝ) (p : ℕ) :
    infiniteCriterion J k (J p) = (prefixCriterion J k (J p) p : EReal) := by
  apply le_antisymm _ (le_iSup (fun n => (prefixCriterion J k (J p) n : EReal)) p)
  apply iSup_le
  intro n
  apply EReal.coe_le_coe_iff.mpr
  rcases le_total n p with h | h
  · exact prefix_mono J k (J p) h
  · exact (prefix_at_order_stat J hJ k p n h).le

/-- For every increasing configuration of points the intercept-only
Poisson criterion has a unique minimizer at rank `ceil k` whenever
`k` is positive and noninteger. The proof is pathwise, so no
independence or distributional hypotheses on the points are needed. -/
theorem infinite_order_stat_strict_min (J : ℕ → ℝ) (hJ : Monotone J)
    (k : ℝ) (p : ℕ) (hk₀ : (p : ℝ) < k) (hk₁ : k < (p : ℝ) + 1)
    {z : ℝ} (hz : z ≠ J p) :
    infiniteCriterion J k (J p) < infiniteCriterion J k z := by
  rw [infinite_at_order_stat J hJ k p,
    ← prefix_at_order_stat J hJ k p (p+1) (Nat.le_succ p)]
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
    (le_iSup (fun n => (prefixCriterion J k z n : EReal)) (p+1))
  exact order_stat_strict_min J hJ k p (p+1) (Nat.lt_succ_self p) hk₀ hk₁ hz

/-- A strict barrier on a sphere contains the whole sublevel set through
its center. A point outside would give, along its segment to the center, a
point on the sphere in the same sublevel set. This is the deterministic
step from (9.75) and (9.76) to tightness. -/
theorem sublevel_inside_sphere {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder V]
    (Q : E → V) (c : E) (r : ℝ) (hr : 0 < r)
    (hc : Convex ℝ {v | Q v ≤ Q c})
    (hs : ∀ v, ‖v - c‖ = r → Q c < Q v)
    {z : E} (hz : Q z ≤ Q c) : ‖z - c‖ < r := by
  by_contra! hlarge
  have hn : 0 < ‖z - c‖ := lt_of_lt_of_le hr hlarge
  let t := r / ‖z - c‖
  have ht : 0 ≤ t := div_nonneg hr.le hn.le
  have ht' : t ≤ 1 := (div_le_one hn).mpr hlarge
  have hseg : Q ((1 - t) • c + t • z) ≤ Q c :=
    hc (show Q c ≤ Q c from le_rfl) hz (sub_nonneg.mpr ht') ht (by ring)
  have heq : (1 - t) • c + t • z - c = t • (z - c) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hrad : ‖(1-t) • c + t • z - c‖ = r := by
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ r hn.ne'
  exact (not_lt_of_ge hseg) (hs _ hrad)

/-- On finite-dimensional parameter spaces, uniform convergence on
closed balls to a continuous criterion with a strict minimum implies
convergence of minimizers of convex sample criteria. This pathwise
version of the argmin step assumes that the criteria already converge
locally uniformly. -/
theorem argmin_tendsto_of_uniform {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {l : Filter I} (q : I → E → ℝ) (Q : E → ℝ) (x : I → E) (c : E)
    (hc : Continuous Q) (hunique : ∀ z, z ≠ c → Q c < Q z)
    (hconv : ∀ i, Convex ℝ {z | q i z ≤ q i c})
    (hmin : ∀ i, q i (x i) ≤ q i c)
    (hlim : ∀ r > 0, TendstoUniformlyOn q Q l (Metric.closedBall c r)) :
    Filter.Tendsto x l (nhds c) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have hsep (z : E) (hz : z ∈ Metric.sphere c r) : Q c < Q z := by
    apply hunique
    rintro rfl
    have : (0 : ℝ) = r := by simpa [Metric.mem_sphere] using hz
    linarith
  obtain ⟨b, hb, hb'⟩ := (isCompact_sphere c r).exists_forall_le' hc.continuousOn hsep
  have herr := Metric.tendstoUniformlyOn_iff.mp (hlim r hr)
    ((b-Q c)/3) (by linarith)
  filter_upwards [herr] with i hi
  rw [dist_eq_norm]
  apply sublevel_inside_sphere (q i) c r hr (hconv i) _ (hmin i)
  intro z hz
  have hzs : z ∈ Metric.sphere c r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have h0 := hi c (Metric.mem_closedBall_self hr.le)
  have h1 := hi z (Metric.sphere_subset_closedBall hzs)
  rw [Real.dist_eq, abs_lt] at h0 h1
  linarith [hb' z hzs]

/-- The uniform lower bound in (9.81) grows at least linearly with
radius. The positive part permits the bound for every value of `b`.
Here `a` is the directional margin and `b` collects the two cutoffs. -/
theorem pj_lower_bound (k a r b : ℝ) (hk : 0 ≤ k) (ha : 0 < a) :
    r - (k+1) * b / a ≤ -k*r + (k+1) * max (a*r-b) 0 / a := by
  have hmul := mul_le_mul_of_nonneg_left (le_max_left (a*r-b) 0)
    (by linarith : 0 ≤ k+1)
  have heq : r - (k+1)*b/a = -k*r + ((k+1)*(a*r-b))/a := by
    field_simp
    ring
  rw [heq]
  exact add_le_add_left (div_le_div_of_nonneg_right hmul ha.le) _

end

end ExtremalQR.Extreme
