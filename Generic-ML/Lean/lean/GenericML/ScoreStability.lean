import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith

/-! Stability of the population BLP slope under changes in a random score. -/
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace GenericML.ScoreStability
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]

def deviation (f : Z → ℝ) (z : Z) : ℝ := f z - ∫ w, f w ∂ν

/-- The usual covariance-to-variance slope, with the covariate distribution
held fixed. The variance lower bound in the theorems ensures identification. -/
def slope (τ f : Z → ℝ) : ℝ :=
  (∫ z, deviation ν τ z * deviation ν f z ∂ν) / variance f ν

private def centered {f : Z → ℝ} (hf : MemLp f 2 ν) : Lp ℝ 2 ν :=
  (hf.sub (memLp_const (∫ t, f t ∂ν))).toLp (deviation ν f)

private theorem centered_ae {f : Z → ℝ} (hf : MemLp f 2 ν) :
    centered ν hf =ᵐ[ν] deviation ν f :=
  (hf.sub (memLp_const (∫ t, f t ∂ν))).coeFn_toLp

private theorem centeredInner {f g : Z → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ⟪centered ν hf, centered ν hg⟫ = ∫ z, deviation ν f z * deviation ν g z ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [centered_ae ν hf, centered_ae ν hg] with z h₁ h₂
  simp [h₁,h₂, mul_comm, RCLike.inner_apply]

private theorem centeredSq {f : Z → ℝ} (hf : MemLp f 2 ν) :
    ‖centered ν hf‖^2 = variance f ν := by
  rw [← real_inner_self_eq_norm_sq, centeredInner]
  rw [variance_eq_integral hf.1.aemeasurable]
  simp [sq, deviation]

private theorem centeredSub {f g : Z → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    centered ν (hf.sub hg) = centered ν hf - centered ν hg := by
  apply Lp.ext
  filter_upwards [centered_ae ν (hf.sub hg), centered_ae ν hf, centered_ae ν hg,
    Lp.coeFn_sub (centered ν hf) (centered ν hg)] with z hd h₁ h₂ hs
  rw [hd, hs]
  simp only [Pi.sub_apply,h₁,h₂,deviation]
  rw [integral_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num))]
  ring

private theorem slopeInner {f τ : Z → ℝ} (hτ : MemLp τ 2 ν) (hf : MemLp f 2 ν) :
    slope ν τ f = ⟪centered ν hτ, EuclideanGeometry.inversion 0 1 (centered ν hf)⟫ := by
  simp only [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, real_inner_smul_right, one_div, centeredInner,
    slope, div_eq_inv_mul, mul_one, inv_pow, centeredSq]

/-- Inversion maps x to x/‖x‖². Its exact distance formula gives the slope
bound without separately estimating the change in numerator and denominator. -/
theorem slopeLipschitz {f g τ : Z → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hτ : MemLp τ 2 ν) {K k : ℝ} (hK : 0 ≤ K) (hk : 0 < k)
    (effect : ∀ᵐ z ∂ν, |τ z| ≤ K) (vf : k ≤ variance f ν) (vg : k ≤ variance g ν) :
    |slope ν τ f - slope ν τ g| ≤
      (K / k) * Real.sqrt (∫ z, (f z - g z)^2 ∂ν) := by
  let x := centered ν hf
  let y := centered ν hg
  let t := centered ν hτ
  have fx : k ≤ ‖x‖^2 := by rwa [centeredSq ν hf]
  have gy : k ≤ ‖y‖^2 := by rwa [centeredSq ν hg]
  have nx : x ≠ 0 := by intro h; rw [h] at fx; simp at fx; linarith
  have ny : y ≠ 0 := by intro h; rw [h] at gy; simp at gy; linarith
  have lx : Real.sqrt k ≤ ‖x‖ := (Real.sqrt_le_iff).2 ⟨norm_nonneg _, fx⟩
  have ly : Real.sqrt k ≤ ‖y‖ := (Real.sqrt_le_iff).2 ⟨norm_nonneg _, gy⟩
  have lk : k ≤ ‖x‖ * ‖y‖ := by
    simpa [← sq, Real.sq_sqrt hk.le] using mul_le_mul lx ly (Real.sqrt_nonneg _) (norm_nonneg _)
  have ht : ‖t‖ ≤ K := by
    have v := variance_le_sq_of_bounded
      (effect.mono (fun z h => (abs_le.mp h : -K ≤ τ z ∧ τ z ≤ K)))
      hτ.1.aemeasurable
    have hsq : ‖t‖^2 ≤ K^2 := by
      change ‖centered ν hτ‖^2 ≤ _
      rw [centeredSq]
      convert v using 2; ring
    nlinarith [norm_nonneg t]
  have d : dist x y ≤ Real.sqrt (∫ z, (f z-g z)^2 ∂ν) := by
    rw [dist_eq_norm]
    have q : ‖x-y‖^2 ≤ ∫ z, (f z-g z)^2 ∂ν := by
      change ‖centered ν hf - centered ν hg‖^2 ≤ _
      rw [← centeredSub, centeredSq]
      exact variance_le_expectation_sq (hf.sub hg).1
    exact (Real.le_sqrt (norm_nonneg _) (integral_nonneg (fun z => sq_nonneg _))).2 q
  have inversion := EuclideanGeometry.dist_inversion_inversion (c := 0) nx ny (1:ℝ)
  simp only [one_pow, dist_zero_right] at inversion
  have invBound : 1 / (‖x‖*‖y‖) ≤ 1/k := one_div_le_one_div_of_le hk lk
  rw [slopeInner ν hτ hf, slopeInner ν hτ hg, ← inner_sub_right]
  calc
    _ ≤ ‖t‖ * ‖EuclideanGeometry.inversion 0 1 x - EuclideanGeometry.inversion 0 1 y‖ :=
      abs_real_inner_le_norm _ _
    _ = ‖t‖ * (1/(‖x‖*‖y‖) * dist x y) := by rw [← dist_eq_norm, inversion]
    _ ≤ K * (1/k * Real.sqrt (∫ z, (f z-g z)^2 ∂ν)) :=
      mul_le_mul ht (mul_le_mul invBound d dist_nonneg (by positivity)) (by positivity) hK
    _ = _ := by ring


variable {Ω : Type*} [MeasurableSpace Ω]

private theorem slopeMeasurable (τ : Z → ℝ) (U : Ω × Z → ℝ)
    (hτ : Measurable τ) (hU : Measurable U) :
    Measurable (fun ω => slope ν τ (fun z => U (ω,z))) := by
  have mU : Measurable (fun ω => ∫ z, U (ω,z) ∂ν) :=
    hU.stronglyMeasurable.integral_prod_right'.measurable
  have mc : Measurable (fun p : Ω × Z => deviation ν (fun z => U (p.1,z)) p.2) :=
    hU.sub (mU.comp measurable_fst)
  have mn : Measurable (fun p : Ω × Z => deviation ν τ p.2 * deviation ν (fun z => U (p.1,z)) p.2) :=
    ((hτ.sub measurable_const).comp measurable_snd).mul mc
  have md := (mc.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := ν)
  have mv (ω : Ω) : variance (fun z => U (ω,z)) ν =
      ∫ z, deviation ν (fun z => U (ω,z)) z ^ 2 ∂ν :=
    variance_eq_integral (hU.comp measurable_prodMk_left).aemeasurable
  simpa only [slope, mv] using
    (mn.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.div md.measurable

/-- A common result for B.1 and B.2. The outer space can contain the data and
one or both split draws. A fixed benchmark is the special case V(ω,z)=v(z).
No independence between the fitted scores is needed for this inequality. -/
theorem algorithmicStability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ : Z → ℝ) (U V : Ω × Z → ℝ) {K k R : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hR : 0 ≤ R)
    (mτ : Measurable τ) (mU : Measurable U) (mV : Measurable V)
    (bτ : ∀ᵐ z ∂ν, |τ z| ≤ K)
    (bounds : ∀ᵐ ω ∂μ, (∀ᵐ z ∂ν, |U (ω,z)| ≤ K ∧ |V (ω,z)| ≤ K) ∧
      k ≤ variance (fun z => U (ω,z)) ν ∧ k ≤ variance (fun z => V (ω,z)) ν)
    (rms : (∫ ω, ∫ z, (U (ω,z) - V (ω,z))^2 ∂ν ∂μ) ≤ R^2) :
    (∫ ω, |slope ν τ (fun z => U (ω,z)) - slope ν τ (fun z => V (ω,z))| ∂μ) ≤
      (K/k * max 1 (2*K)) * min R 1 := by
  let q := fun ω => ∫ z, (U (ω,z) - V (ω,z))^2 ∂ν
  let d := fun ω => Real.sqrt (q ω)
  let loss := fun ω => |slope ν τ (fun z => U (ω,z)) - slope ν τ (fun z => V (ω,z))|
  have mq : Measurable q := ((mU.sub mV).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have md : Measurable d := Real.continuous_sqrt.measurable.comp mq
  have ml : Measurable loss := continuous_abs.measurable.comp ((slopeMeasurable ν τ U mτ mU).sub (slopeMeasurable ν τ V mτ mV))
  have qpos (ω : Ω) : 0 ≤ q ω := integral_nonneg (fun z => sq_nonneg _)
  have ht : MemLp τ 2 ν := MemLp.of_bound mτ.aestronglyMeasurable K (by simpa using bτ)
  have estimates : ∀ᵐ ω ∂μ, loss ω ≤ K/k * d ω ∧ d ω ≤ 2*K := by
    filter_upwards [bounds] with ω h
    have uf : MemLp (fun z => U (ω,z)) 2 ν := MemLp.of_bound
      (mU.comp measurable_prodMk_left).aestronglyMeasurable K (h.1.mono (fun _ w => w.1))
    have vf : MemLp (fun z => V (ω,z)) 2 ν := MemLp.of_bound
      (mV.comp measurable_prodMk_left).aestronglyMeasurable K (h.1.mono (fun _ w => w.2))
    refine ⟨slopeLipschitz ν uf vf ht hK hk bτ h.2.1 h.2.2, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    have sqb : ∀ᵐ z ∂ν, (U (ω,z)-V (ω,z))^2 ≤ (2*K)^2 := by
      filter_upwards [h.1] with z bz
      have l := abs_le.mp bz.1
      have r := abs_le.mp bz.2
      have base : |U (ω,z) - V (ω,z)| ≤ 2*K := abs_le.mpr ⟨by linarith, by linarith⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) base 2
    have hq := integral_mono_ae (uf.sub vf).integrable_sq (integrable_const ((2*K)^2)) sqb
    simpa only [q, integral_const, measureReal_univ_eq_one, one_smul] using hq
  have bd := estimates.mono (fun ω h => h.2)
  have dLp : MemLp d 2 μ := MemLp.of_bound md.aestronglyMeasurable (2*K)
    (bd.mono (fun ω h => by simpa only [Real.norm_eq_abs, d, abs_of_nonneg (Real.sqrt_nonneg _)] using h))
  have dInt := dLp.integrable (by norm_num)
  have lInt : Integrable loss μ := (dInt.const_mul (K/k)).mono' ml.aestronglyMeasurable
    (estimates.mono (fun ω h => by simpa only [Real.norm_eq_abs, abs_abs,loss] using h.1))
  have ed := integral_mono_ae lInt (dInt.const_mul (K/k)) (estimates.mono (fun _ h => h.1))
  rw [integral_const_mul] at ed
  have d2 (ω : Ω) : d ω ^ 2 = q ω := Real.sq_sqrt (qpos _)
  have vpos := variance_nonneg d μ
  rw [variance_def' dLp] at vpos
  simp only [Pi.pow_apply, d2] at vpos
  have edR : (∫ ω, d ω ∂μ) ≤ R := le_of_sq_le_sq (by linarith) hR
  have edK := integral_mono_ae dInt (integrable_const (2*K)) bd
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at edK
  have cpos : 0 ≤ K/k := div_nonneg hK hk.le
  have big := le_max_right (1:ℝ) (2*K)
  have one := le_max_left (1:ℝ) (2*K)
  by_cases h : R ≤ 1
  · rw [min_eq_left h]
    calc
      _ ≤ (K/k) * R := ed.trans (mul_le_mul_of_nonneg_left edR cpos)
      _ ≤ (K/k * max 1 (2*K)) * R :=
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left one cpos) hR
  · rw [min_eq_right (le_of_not_ge h), mul_one]
    exact ed.trans (mul_le_mul_of_nonneg_left (edK.trans big) cpos)

/-- Lemma B.1, with a deterministic pseudo-true score. -/
theorem pseudoConsistency (μ : Measure Ω) [IsProbabilityMeasure μ]
    (τ v : Z → ℝ) (U : Ω × Z → ℝ) {K k R : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hR : 0 ≤ R)
    (mτ : Measurable τ) (mv : Measurable v) (mU : Measurable U)
    (bτ : ∀ᵐ z ∂ν, |τ z| ≤ K) (bv : ∀ᵐ z ∂ν, |v z| ≤ K) (vv : k ≤ variance v ν)
    (bounds : ∀ᵐ ω ∂μ, (∀ᵐ z ∂ν, |U (ω,z)| ≤ K) ∧ k ≤ variance (fun z => U (ω,z)) ν)
    (rms : (∫ ω, ∫ z, (U (ω,z) - v z)^2 ∂ν ∂μ) ≤ R^2) :
    (∫ ω, |slope ν τ (fun z => U (ω,z)) - slope ν τ v| ∂μ) ≤
      (K/k * max 1 (2*K)) * min R 1 := by
  apply algorithmicStability ν μ τ U (fun p => v p.2) hK hk hR mτ mU
    (mv.comp measurable_snd) bτ _ rms
  filter_upwards [bounds] with ω h
  exact ⟨h.1.and bv, h.2, vv⟩

end
end GenericML.ScoreStability
