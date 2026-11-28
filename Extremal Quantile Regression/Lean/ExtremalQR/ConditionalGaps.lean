import ExtremalQR.FeasibleInputs

/-! Under R3 a population quantile spacing, divided by its reference spacing,
tends to the design weight uniformly over the support. Cauchy's mean value
theorem evaluates both derivatives at the same intermediate level. -/
open Filter Set
open scoped Topology
namespace ExtremalQR.Curvature

variable {X : Type*} {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}

theorem QuantileDensities.derivatives_uniform (D : QuantileDensities Q q K ξ)
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi) :
    ∀ ε > 0, ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ x, |deriv (q x) p/deriv Q p-(K x)^ξ| < ε := by
  intro ε hε
  by_contra hn
  have bad := not_eventually.mp hn
  simp only [not_forall,not_lt] at bad
  obtain ⟨p,hp,hw⟩ := exists_seq_forall_of_frequently bad
  choose x hx using hw
  obtain ⟨v,hv,j,hj,hK⟩ := isCompact_Icc.tendsto_subseq (fun n => bound (x n))
  have vp := hlo.trans_le hv.1
  have h := derivativeRatio D (x := x ∘ j) (u := fun _ => 1) (hp.comp hj.tendsto_atTop)
    tendsto_const_nhds hK vp
  have hpow := (Real.continuousAt_rpow_const v ξ (Or.inl vp.ne')).tendsto.comp hK
  have hz := h.sub hpow
  simp only [sub_self] at hz
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
  exact (not_lt_of_ge (hx (j n))) (by simpa [Real.dist_eq,Function.comp_def] using hn)

theorem QuantileDensities.spacing_shape (D : QuantileDensities Q q K ξ)
    {lo hi : ℝ} (hlo : 0 < lo) (bound : ∀ x, K x ∈ Icc lo hi)
    {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) {m : ℝ} (hm : 1 < m) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |(q x (m*p n)-q x (p n))/(Q (m*p n)-Q (p n))-(K x)^ξ| < ε := by
  intro ε hε
  obtain ⟨c,hc,hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((D.differentiable.and D.positive).and (D.derivatives_uniform hlo bound ε hε))
  have hupper : Tendsto (fun n => m*p n) atTop (𝓝 0) := by simpa using (tendsto_nhdsWithin_iff.mp hp).1.const_mul m
  filter_upwards [(tendsto_nhdsWithin_iff.mp hp).2,hupper.eventually_lt_const hc,D.gap_positive hp hm] with n hn hu hg x
  change 0 < p n at hn
  have less : p n < m*p n := lt_mul_of_one_lt_left hn hm
  have inside {y : ℝ} (hy : y ∈ Icc (p n) (m*p n)) : y ∈ Ioo 0 c :=
    ⟨hn.trans_le hy.1,hy.2.trans_lt hu⟩
  have dQ {y} (hy : y ∈ Icc (p n) (m*p n)) := (hall (inside hy)).1.1.1
  have dq {y} (hy : y ∈ Icc (p n) (m*p n)) := (hall (inside hy)).1.1.2 x
  obtain ⟨u,hu,he⟩ := exists_ratio_deriv_eq_ratio_slope (q x) less
    (fun y hy => (dq hy).continuousAt.continuousWithinAt) (fun y hy => (dq (Ioo_subset_Icc_self hy)).differentiableWithinAt)
    Q (fun y hy => (dQ hy).continuousAt.continuousWithinAt) (fun y hy => (dQ (Ioo_subset_Icc_self hy)).differentiableWithinAt)
  have h := hall (inside (Ioo_subset_Icc_self hu))
  have eq : (q x (m*p n)-q x (p n))/(Q (m*p n)-Q (p n)) = deriv (q x) u/deriv Q u := by
    apply (div_eq_div_iff hg.ne' h.1.2.ne').mpr
    linarith only [he]
  rw [eq]
  exact h.2 x

end ExtremalQR.Curvature
