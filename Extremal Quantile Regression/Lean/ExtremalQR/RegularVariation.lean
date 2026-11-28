import ExtremalQR.Curvature
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Condition R3(ii) specifies limits at each fixed positive multiplier. The curvature
calculation also uses multipliers that vary with the quantile level. We prove the uniform
convergence theorem for measurable regularly varying functions at zero. In logarithmic
coordinates two translated intervals overlap. Outside two exceptional sets of vanishing
Lebesgue measure, the fixed-shift estimates on those intervals control the moving shift. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ExtremalQR.Curvature

private noncomputable def increment (f : ℝ → ℝ) (α p u : ℝ) : ℝ :=
  Real.log (f (Real.exp u * p)) - Real.log (f p) - α * u

private theorem positive_product_level {s p : ℕ → ℝ} {a : ℝ}
    (hs : Tendsto s atTop (𝓝 a)) (ha : 0 < a) (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) :
    Tendsto (fun n => s n * p n) atTop (𝓝[>] (0:ℝ)) := by
  obtain ⟨h0,hpos⟩ := tendsto_nhdsWithin_iff.mp hp
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hs.mul h0,
    (hs.eventually_const_lt ha).and hpos |>.mono fun _ h => mul_pos h.1 h.2⟩

/-- The sequential moving-multiplier form of the uniform convergence theorem.
The hypotheses require only pointwise regular variation and eventual positivity. -/
theorem moving_ratio_of_measurable_rv {f : ℝ → ℝ} {α a : ℝ} (hf : Measurable f)
    (positive : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < f p)
    (rv : ∀ s : ℝ, 0 < s → Tendsto (fun p => f (s*p)/f p) (𝓝[>] 0) (𝓝 (s^α)))
    {p s : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[>] (0:ℝ))) (hs : Tendsto s atTop (𝓝 a))
    (ha : 0 < a) : Tendsto (fun n => f (s n*p n)/f (p n)) atTop (𝓝 (a^α)) := by
  let h := fun n => Real.log (s n)
  let c := Real.log a
  have hh : Tendsto h atTop (𝓝 c) := hs.log ha.ne'
  have hsp := positive_product_level hs ha hp
  have fixed {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝[>] (0:ℝ))) (u : ℝ) :
      Tendsto (fun n => increment f α (q n) u) atTop (𝓝 0) := by
    have hr := ((rv (Real.exp u) (Real.exp_pos u)).comp hq).log
      (Real.rpow_pos_of_pos (Real.exp_pos u) α).ne'
    rw [Real.log_rpow (Real.exp_pos u), Real.log_exp] at hr
    have hqu := positive_product_level tendsto_const_nhds (Real.exp_pos u) hq
    apply (show Tendsto (fun n => Real.log (f (Real.exp u*q n)/f (q n)) - α*u)
      atTop (𝓝 0) by simpa using hr.sub_const (α*u)).congr'
    filter_upwards [hq.eventually positive,hqu.eventually positive] with n hn hu
    simp [increment, Real.log_div hu.ne' hn.ne']
  have badMass {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝[>] (0:ℝ))) (lo hi δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => volume ({u | δ ≤ |increment f α (q n) u|} ∩ Icc lo hi)) atTop (𝓝 0) := by
    let μ := volume.restrict (Icc lo hi)
    have hm (n : ℕ) : Measurable (fun u => increment f α (q n) u) := by
      unfold increment
      fun_prop
    have hg := tendstoInMeasure_of_tendsto_ae (μ := μ) (fun n => (hm n).aestronglyMeasurable)
      (ae_of_all _ fun u => fixed hq u)
    simpa only [Real.dist_eq, sub_zero, μ, Measure.restrict_apply' measurableSet_Icc] using hg δ hδ
  have moving : Tendsto (fun n => increment f α (p n) (h n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε/2
    have hδ : 0 < δ := half_pos hε
    let A := fun n => {u | δ ≤ |increment f α (p n) u|} ∩ Icc (c-1) (c+2)
    let B := fun n => {u | δ ≤ |increment f α (s n*p n) u|} ∩ Icc (0:ℝ) 1
    have hmass : Tendsto (fun n => volume (A n) + volume (B n)) atTop (𝓝 0) := by
      simpa [A,B] using (badMass hp (c-1) (c+2) δ hδ).add (badMass hsp 0 1 δ hδ)
    filter_upwards [hmass.eventually_lt_const (by norm_num : (0:ℝ≥0∞) < 1),
      hh.eventually_const_lt (show c-1<c by linarith),hh.eventually_lt_const (show c<c+1 by linarith),
      hs.eventually_const_lt ha] with n hm hl hu hsn
    have he : ∃ u ∈ Icc (0:ℝ) 1, h n+u ∉ A n ∧ u ∉ B n := by
      by_contra! hn
      have sub : Icc (0:ℝ) 1 ⊆ ((fun u => h n+u) ⁻¹' A n) ∪ B n := by
        intro u hmem
        by_cases hx : h n+u ∈ A n
        · exact Or.inl hx
        · exact Or.inr (hn u hmem hx)
      have le := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
      rw [measure_preimage_add, Real.volume_Icc] at le
      norm_num at le
      exact (not_le_of_gt hm) le
    obtain ⟨u, hI, hA, hB⟩ := he
    have hI' : h n+u ∈ Icc (c-1) (c+2) := ⟨by linarith [hI.1],by linarith [hI.2]⟩
    have h₁ : |increment f α (p n) (h n + u)| < δ :=
      lt_of_not_ge fun H => hA ⟨H,hI'⟩
    have h₂ : |increment f α (s n*p n) u| < δ :=
      lt_of_not_ge fun H => hB ⟨H,hI⟩
    have hid : increment f α (p n) (h n) =
        increment f α (p n) (h n+u) - increment f α (s n*p n) u := by
      simp only [increment, h, Real.exp_add, Real.exp_log hsn]
      rw [show s n * Real.exp u * p n = Real.exp u * (s n*p n) by ring]
      ring
    rw [Real.dist_eq, sub_zero,hid]
    exact (abs_sub _ _).trans_lt (by dsimp [δ] at h₁ h₂; linarith)
  have hlog := moving.add (hh.const_mul α)
  have hrat : Tendsto (fun n => Real.log (f (s n*p n)/f (p n))) atTop (𝓝 (α*c)) := by
    simp only [zero_add] at hlog
    apply hlog.congr'
    filter_upwards [hp.eventually positive,hsp.eventually positive,hs.eventually_const_lt ha] with n hn hu hsn
    simp [increment,h,Real.exp_log hsn,Real.log_div hu.ne' hn.ne']
  have he := Real.continuous_exp.continuousAt.tendsto.comp hrat
  rw [show Real.exp (α*c) = a^α by simp [c,Real.rpow_def_of_pos ha,mul_comm]] at he
  apply he.congr'
  filter_upwards [hp.eventually positive,hsp.eventually positive] with n hn hu
  exact Real.exp_log (div_pos hu hn)

/-- Pointwise regular variation is uniform on every compact interval of positive
multipliers. In particular the reference quantile derivative in R3(ii) is measurable
by `measurable_deriv`, so no extra uniformity assumption is needed in (9.54). -/
theorem localUniformRV_of_measurable {f : ℝ → ℝ} {α : ℝ} (hf : Measurable f)
    (positive : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < f p)
    (rv : ∀ s : ℝ, 0 < s → Tendsto (fun p => f (s*p)/f p) (𝓝[>] 0) (𝓝 (s^α))) :
    LocalUniformRV f α := by
  intro a b ha _ ε hε
  by_contra hn
  have hbad := not_eventually.mp hn
  simp only [not_forall,not_le] at hbad
  obtain ⟨p,hp,hw⟩ := exists_seq_forall_of_frequently hbad
  choose s hI hs using hw
  obtain ⟨v,hv,j,hj,hl⟩ := isCompact_Icc.tendsto_subseq hI
  have hvpos := ha.trans_le hv.1
  have hratio := moving_ratio_of_measurable_rv hf positive rv (hp.comp hj.tendsto_atTop) hl hvpos
  have hpow := (Real.continuousAt_rpow_const v α (Or.inl hvpos.ne')).tendsto.comp hl
  have hz := hratio.sub hpow
  simp only [sub_self] at hz
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
  exact (not_le_of_gt (hs (j n))) (by simpa [Real.dist_eq] using hn.le)

end ExtremalQR.Curvature
