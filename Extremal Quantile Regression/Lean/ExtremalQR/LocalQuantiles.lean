import ExtremalQR.RegularVariation
import ExtremalQR.Inversion

/-! At an intermediate rank, moving a conditional quantile by one estimation unit
changes its probability by order `p / √(pT)`. We derive the coefficient of that
change from R3, first in quantile coordinates and then by bracketing the CDF.
The design may vary throughout both calculations. -/

open Filter Set
open scoped Topology Interval
namespace ExtremalQR.Curvature
open ExtremalQR.Inversion ExtremalQR.Intermediate

/-- The quantile-density assumptions of R3, with a common lower-tail interval.
`Q` is the reference quantile and `q x` is the conditional quantile. -/
structure QuantileDensities {X : Type*} (Q : ℝ → ℝ) (q : X → ℝ → ℝ)
    (K : X → ℝ) (ξ : ℝ) : Prop where
  differentiable : ∀ᶠ p in 𝓝[>] (0:ℝ), DifferentiableAt ℝ Q p ∧ ∀ x, DifferentiableAt ℝ (q x) p
  positive : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < deriv Q p
  variation : ∀ s : ℝ, 0 < s → Tendsto (fun p => deriv Q (s*p)/deriv Q p)
    (𝓝[>] 0) (𝓝 (s^(-ξ-1)))
  equivalent : ∀ ε > 0, ∀ᶠ p in 𝓝[>] (0:ℝ), ∀ x,
    |deriv (q x) p / (deriv Q (p/K x)/K x) - 1| < ε

variable {X : Type*} {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}

private theorem smallInterval {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ)))
    {a b : ℝ} (ha : 0 < a) {P : ℝ → Prop} (hP : ∀ᶠ u in 𝓝[>] (0:ℝ), P u) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc a b, P (s*p n) := by
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  obtain ⟨h0,hp'⟩ := tendsto_nhdsWithin_iff.mp hp
  have he : Tendsto (fun n => b*p n) atTop (𝓝 0) := by simpa using h0.const_mul b
  filter_upwards [hp',he.eventually_lt_const hδ] with n hn hd s hs
  exact hgood ⟨mul_pos (ha.trans_le hs.1) hn,(mul_le_mul_of_nonneg_right hs.2 hn.le).trans_lt hd⟩

theorem QuantileDensities.spacing (D : QuantileDensities Q q K ξ) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) {m : ℝ} (hm : 1 < m) :
    Tendsto (fun n => (Q (m*p n)-Q (p n))/(p n*deriv Q (p n))) atTop (𝓝 (curvature m ξ)) := by
  apply spacingCurvature Q hm hp
  · exact smallInterval hp zero_lt_one (D.differentiable.mono fun _ h => h.1)
  · exact localUniformRV_of_measurable (measurable_deriv Q) D.positive D.variation

theorem QuantileDensities.gap_positive (D : QuantileDensities Q q K ξ) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) {m : ℝ} (hm : 1 < m) :
    ∀ᶠ n in atTop, 0 < Q (m*p n)-Q (p n) := by
  filter_upwards [(D.spacing hp hm).eventually_const_lt (curvature_pos hm ξ),hp.eventually D.positive,
    (tendsto_nhdsWithin_iff.mp hp).2] with n hr hd hn
  exact (div_pos_iff_of_pos_right (mul_pos hn hd)).mp hr

theorem derivativeRatio (D : QuantileDensities Q q K ξ) {p u : ℕ → ℝ} {x : ℕ → X} {k : ℝ}
    (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hu : Tendsto u atTop (𝓝 1))
    (hk : Tendsto (fun n => K (x n)) atTop (𝓝 k)) (hk' : 0 < k) :
    Tendsto (fun n => deriv (q (x n)) (u n*p n)/deriv Q (p n)) atTop (𝓝 (k^ξ)) := by
  have product {s : ℕ → ℝ} {a : ℝ} (h : Tendsto s atTop (𝓝 a)) (ha : 0 < a) :
      Tendsto (fun n => s n*p n) atTop (𝓝[>] (0:ℝ)) := by
    obtain ⟨h0,hpos⟩ := tendsto_nhdsWithin_iff.mp hp
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.mul h0,
      ((h.eventually_const_lt ha).and hpos).mono fun _ H => mul_pos H.1 H.2⟩
  have hK := hu.div hk hk'.ne'
  rw [one_div] at hK
  have hr := moving_ratio_of_measurable_rv (measurable_deriv Q) D.positive D.variation hp hK (inv_pos.mpr hk')
  have he : Tendsto (fun n => deriv (q (x n)) (u n*p n) /
      (deriv Q (u n*p n/K (x n))/K (x n))) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact ((product hu zero_lt_one).eventually (D.equivalent ε hε)).mono fun n hn => hn (x n)
  have hh := he.mul (hr.div hk hk'.ne')
  have hid : (k⁻¹)^(-ξ-1)/k = k^ξ := by
    rw [Real.inv_rpow hk'.le, ← Real.rpow_neg hk'.le,
      show -(-ξ-1) = ξ+1 by ring, Real.rpow_add_one hk'.ne', mul_div_cancel_right₀ _ hk'.ne']
  rw [one_mul,hid] at hh
  apply hh.congr'
  filter_upwards [hk.eventually_const_lt hk', (product hK (inv_pos.mpr hk')).eventually D.positive,hp.eventually D.positive]
    with n hn hd hpD
  have eq : u n / K (x n) * p n = u n * p n / K (x n) := by ring
  simp only [Pi.div_apply] at hd ⊢
  rw [eq] at hd ⊢
  field_simp [hn.ne',hd.ne',hpD.ne']
  ring

private theorem increment_meanValue (g : ℝ → ℝ) (t : ℝ)
    (hd : ∀ u ∈ [[(1:ℝ),t]], DifferentiableAt ℝ g u) :
    ∃ u ∈ [[(1:ℝ),t]], g t-g 1 = (t-1)*deriv g u := by
  have aux {a b : ℝ} (hab : a < b) (hd : ∀ u ∈ Icc a b, DifferentiableAt ℝ g u) :
      ∃ u ∈ Icc a b, g b-g a = (b-a)*deriv g u := by
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope g hab (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u ⟨hu.1.le,hu.2.le⟩).differentiableWithinAt)
    exact ⟨u,⟨hu.1.le,hu.2.le⟩,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩
  rcases lt_trichotomy 1 t with ht | ht | ht
  · rw [uIcc_of_le ht.le] at hd ⊢
    exact aux ht hd
  · subst t
    exact ⟨1,left_mem_uIcc,by simp⟩
  · rw [uIcc_of_ge ht.le] at hd ⊢
    obtain ⟨u,hu,he⟩ := aux ht hd
    exact ⟨u,hu,by linear_combination -he⟩

/-- The expansion of the conditional quantile at probability `p(1+t/L)`, in
units of the reference spacing divided by `L`. In the paper `L = √(pT)`. -/
theorem QuantileDensities.local_quantile (D : QuantileDensities Q q K ξ) {p L : ℕ → ℝ}
    {x : ℕ → X} {k m : ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ)))
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => K (x n)) atTop (𝓝 k))
    (hk' : 0 < k) (hm : 1 < m) (t : ℝ) :
    Tendsto (fun n => L n *
      (q (x n) ((1+t/L n)*p n) - q (x n) (p n)) / (Q (m*p n)-Q (p n))) atTop
      (𝓝 (t * k^ξ / curvature m ξ)) := by
  classical
  let r := fun n => 1+t/L n
  have hr : Tendsto r atTop (𝓝 1) := by simpa [r] using ((tendsto_const_nhds (x:=t)).div_atTop hL).const_add 1
  have hd := smallInterval (b := 2) hp (show (0:ℝ) < 1/2 by norm_num) D.differentiable
  let g := fun n u => q (x n) (u*p n)
  have hmvt : ∀ᶠ n in atTop, ∃ u ∈ [[(1:ℝ),r n]],
      g n (r n)-g n 1 = (r n-1)*(deriv (q (x n)) (u*p n)*p n) := by
    filter_upwards [hd,hr.eventually_const_lt (by norm_num : (1/2:ℝ)<1),
      hr.eventually_lt_const (by norm_num : (1:ℝ)<2)] with n hn hlo hhi
    have H (u : ℝ) (hu : u ∈ [[(1:ℝ),r n]]) : HasDerivAt (g n) (deriv (q (x n)) (u*p n)*p n) u := by
      have hI : u ∈ Icc (1/2:ℝ) 2 := by
        rcases mem_uIcc.mp hu with h|h
        · exact ⟨le_trans (by norm_num) h.1, h.2.trans hhi.le⟩
        · exact ⟨hlo.le.trans h.1, h.2.trans (by norm_num)⟩
      simpa [g,Function.comp_def] using ((hn u hI).2 (x n)).hasDerivAt.comp u ((hasDerivAt_id u).mul_const (p n))
    obtain ⟨u,hu,he⟩ := increment_meanValue (g n) (r n) fun u hu => (H u hu).differentiableAt
    exact ⟨u,hu,by rwa [← (H u hu).deriv]⟩
  let u := fun n => if h : ∃ u ∈ [[(1:ℝ),r n]],
      g n (r n)-g n 1 = (r n-1)*(deriv (q (x n)) (u*p n)*p n) then h.choose else 1
  have hall := hmvt.mono fun n hn => (show u n ∈ [[(1:ℝ),r n]] ∧
      g n (r n)-g n 1 = (r n-1)*(deriv (q (x n)) (u n*p n)*p n) by simpa [u,hn] using hn.choose_spec)
  have hu : Tendsto u atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => min 1 (r n)) (h := fun n => max 1 (r n))
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).min hr
    · simpa using (tendsto_const_nhds (x := (1:ℝ))).max hr
    · exact hall.mono fun _ h => h.1.1
    · exact hall.mono fun _ h => h.1.2
  have h := ((derivativeRatio D hp hu hk hk').const_mul t).div (D.spacing hp hm) (curvature_pos hm ξ).ne'
  apply h.congr'
  filter_upwards [hall,hL.eventually_gt_atTop 0,(tendsto_nhdsWithin_iff.mp hp).2,hp.eventually D.positive,D.gap_positive hp hm]
    with n hn hl hpn hdn hgap
  have eq := hn.2
  simp only [g,one_mul,r,add_sub_cancel_left] at eq
  rw [eq]
  change 0 < p n at hpn
  dsimp only [Pi.div_apply]
  field_simp [hl.ne',hpn.ne',hdn.ne',hgap.ne']
  ring

/-- Inversion gives the change in the actual conditional CDF at a displacement
of `v` estimation units. The cut inequalities suffice even for generalized inverses. -/
theorem QuantileDensities.local_cdf (D : QuantileDensities Q q K ξ) (F : X → ℝ → ℝ)
    (cut : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (F x) u (q x u))
    {p L v : ℕ → ℝ} {x : ℕ → X} {k m w : ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ)))
    (hL : Tendsto L atTop atTop) (hk : Tendsto (fun n => K (x n)) atTop (𝓝 k))
    (hk' : 0 < k) (hm : 1 < m) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => L n * (F (x n) (q (x n) (p n) + v n*(Q (m*p n)-Q (p n))/L n) / p n-1))
      atTop (𝓝 (w*curvature m ξ/k^ξ)) := by
  let gap := fun n => Q (m*p n)-Q (p n)
  let y := fun n => q (x n) (p n) + v n*gap n/L n
  let r := fun t n => (1+t/L n)*p n
  have hcut (t : ℝ) : ∀ᶠ n in atTop, QuantileCut (F (x n)) (r t n) (q (x n) (r t n)) := by
    have hr : Tendsto (fun n => 1+t/L n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x:=t)).div_atTop hL).const_add 1
    obtain ⟨h0,hpos⟩ := tendsto_nhdsWithin_iff.mp hp
    have h : Tendsto (r t) atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [r] using hr.mul h0,
       ((hr.eventually_const_lt zero_lt_one).and hpos).mono fun _ hh => mul_pos hh.1 hh.2⟩
    exact (h.eventually cut).mono fun n H => H (x n)
  have hK := Real.rpow_pos_of_pos hk' ξ
  have hc := curvature_pos hm ξ
  have hg := D.gap_positive hp hm
  have hb := (tendsto_nhdsWithin_iff.mp hp).2
  have hpos := hL.eventually_gt_atTop 0
  apply tendsto_order.mpr
  constructor
  · intro t ht
    have ht' : t*k^ξ/curvature m ξ < w := by
      rw [div_lt_iff₀ hc]; exact (lt_div_iff₀ hK).mp ht
    filter_upwards [(D.local_quantile hp hL hk hk' hm t).eventually_lt hv ht', hcut t,hg,hb,hpos]
      with n H Hcut Hgap Hpn HL
    have hy : q (x n) (r t n) < y n := by
      rw [div_lt_iff₀ Hgap] at H
      dsimp [y,gap,r]
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ HL]
      linarith
    have hprob := Hcut.above _ hy
    change t < L n * (F (x n) (y n)/p n - 1)
    have hrel := (lt_div_iff₀ (show 0 < p n from Hpn)).mpr hprob
    change 1+t/L n < F (x n) (y n)/p n at hrel
    rw [mul_comm, ← div_lt_iff₀ HL]
    linarith
  · intro t ht
    obtain ⟨t',hwt,htt⟩ := exists_between ht
    have ht' : w < t'*k^ξ/curvature m ξ := by
      rw [lt_div_iff₀ hc]; exact (div_lt_iff₀ hK).mp hwt
    filter_upwards [hv.eventually_lt (D.local_quantile hp hL hk hk' hm t') ht', hcut t',hg,hb,hpos]
      with n H Hcut Hgap Hpn HL
    have hy : y n < q (x n) (r t' n) := by
      rw [lt_div_iff₀ Hgap] at H
      dsimp [y,gap,r]
      rw [add_comm,← lt_sub_iff_add_lt, div_lt_iff₀ HL]
      linarith
    have hprob := Hcut.below _ hy
    change L n * (F (x n) (y n)/p n - 1) < t
    apply lt_of_le_of_lt _ htt
    rw [mul_comm, ← le_div_iff₀ HL]
    have hrel := (div_le_iff₀ (show 0 < p n from Hpn)).mpr hprob
    change F (x n) (y n)/p n ≤ 1+t'/L n at hrel
    linarith

end ExtremalQR.Curvature
