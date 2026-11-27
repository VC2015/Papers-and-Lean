import Plackett
import ProbabilityDensity
import IndicatorCorrelation
import RankTransform
import ThresholdCovariance

/-! The local and global covariance identities in supplemental Lemma A.2.
An arbitrary threshold event is used in the local formula, so that a top
atom in the outcome distribution causes no problem at finite thresholds.
In the global formula the outcome score must admit a real integrable version. -/
open MeasureTheory Set ProbabilityTheory
open DRSelection.Gaussian DRSelection.Gaussian.Plackett DRSelection.ThresholdCovariance
noncomputable section
namespace DRSelection.GaussianCovariance

def barRho (m : ℝ) (rho : ℝ → ℝ) :=
  ∫ d, ∫ r in (0:ℝ)..rho d, jointPdf m d r / pdf m

/-- A constant local correlation equals its selection-score average. -/
theorem barRho_const (m r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
    barRho m (fun _ => r) = r := by
  simp only [barRho, intervalIntegral.integral_div,integral_div,
    average_jointPdf m 0 r (by norm_num [mem_Icc]) hr,sub_zero]
  exact mul_div_cancel_right₀ _ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'

private theorem integrated (m : ℝ) (rho : ℝ → ℝ) (hr : ∀ d, rho d ∈ Icc (-1:ℝ) 1) :
    pdf m * barRho m rho = ∫ d, curve m d (rho d) - Phi m * Phi d := by
  unfold barRho
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with d
  rw [intervalIntegral.integral_div]
  have hpos : pdf m ≠ 0 := (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
  rw [mul_comm (pdf m), div_mul_cancel₀ _ hpos, integral_jointPdf _ _ _ _ (by norm_num [mem_Icc]) (hr d),curve_zero]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A variable with standard normal law has finite second moment. -/
theorem memLp_two_of_standard_law {X : Ω → ℝ} (hX : Measurable X)
    (lawX : P.map X = gaussianReal 0 1) : MemLp X 2 P := by
  apply (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2
  have hp : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
    have he := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (-1:ℝ) < 2)).const_mul (Real.sqrt (2*Real.pi))⁻¹
    apply he.congr
    filter_upwards with v
    simp only [Real.rpow_two,toReal_gaussianPDF,smul_eq_mul,gaussianPDFReal,
      NNReal.coe_one,mul_one,sub_zero]
    rw [show -(1 / 2 : ℝ) * v^2 = -(v^2) / 2 by ring]
    ring
  rw [←lawX] at hp
  exact hp.comp_aemeasurable hX.aemeasurable

/-- Local outcome-event covariance from the LGR and a standard normal selection
score. The `hjoint` hypothesis is the defining equation of the local correlation. -/
theorem local_covariance (A : Set Ω) (hA : MeasurableSet A) {X : Ω → ℝ} (hX : Measurable X)
    (lawX : P.map X = gaussianReal 0 1) (m : ℝ)
    (hm : P.real A = Phi m) (rho : ℝ → ℝ) (hr : ∀ d, rho d ∈ Icc (-1:ℝ) 1)
    (hjoint : ∀ d : ℝ, P.real (A ∩ {w | X w ≤ d}) = curve m d (rho d)) :
    cov P (A.indicator (fun _ => 1)) X = -pdf m * barRho m rho := by
  have iX := (memLp_two_of_standard_law P hX lawX).integrable (by norm_num)
  have HX (d : ℝ) : P.real {w | X w ≤ d} = Phi d := by
    rw [phi_eq_gaussian_probability, ← lawX, Measure.real, Measure.real, Measure.map_apply hX measurableSet_Iic]
    rfl
  rw [event_covariance A hA hX iX,neg_mul,integrated _ _ hr]
  congr 1
  apply integral_congr_ae
  filter_upwards with d
  rw [hjoint,hm,HX]

/-- Express score thresholds as rank thresholds, allowing the ordinary rank
to equal one with positive probability. -/
def rankCut (Y : Ω → ℝ) (u : ℝ) : Set Ω := {w | cdf (P.map Y) (Y w) ≤ u}

theorem rankCut_idempotent {Y : Ω → ℝ} (hY : Measurable Y) {u : ℝ} (hu : 0 ≤ u) :
    rankCut P Y u = rankCut P Y (P.real (rankCut P Y u)) := by
  let μ := P.map Y
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map hY.aemeasurable
  have hs : MeasurableSet {x | cdf μ x ≤ u} :=
    measurableSet_le (monotone_cdf μ).measurable measurable_const
  have hm : μ.real {x | cdf μ x ≤ u} = P.real (rankCut P Y u) := by
    rw [Measure.real, Measure.map_apply hY hs]
    rfl
  have he := congrArg (Set.preimage Y) (RankTransform.rank_event_idempotent μ hu)
  rw [hm] at he
  exact he

theorem local_rank_threshold {Y X : Ω → ℝ} (hY : Measurable Y) (hX : Measurable X)
    (lawX : P.map X = gaussianReal 0 1) (y : ℝ)
    (hi : P.real (rankCut P Y (Phi y)) ∈ Ioo (0:ℝ) 1)
    (rho : ℝ → ℝ) (hr : ∀ d, rho d ∈ Icc (-1:ℝ) 1)
    (hjoint : ∀ d : ℝ, P.real (rankCut P Y (Phi y) ∩ {w | X w ≤ d}) =
      curve (score (P.real (rankCut P Y (Phi y)))) d (rho d)) :
    let m := score (P.real (rankCut P Y (Phi y)))
    cov P ((rankCut P Y (Phi m)).indicator (fun _ => 1)) X = -pdf m * barRho m rho := by
  dsimp only
  rw [phi_score hi, ← rankCut_idempotent P hY (phi_mem_unit y).1]
  letI : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map hY.aemeasurable
  exact local_covariance P _ (measurableSet_le ((monotone_cdf _).measurable.comp hY)
    measurable_const) hX lawX _ (phi_score hi).symm rho hr hjoint

/-- Integrating the local formula yields the global covariance for any real
outcome score with finite first and joint moments against the selection score.
At a degenerate threshold the integrand is set to zero. -/
theorem global {Z X : Ω → ℝ} (hZ : Measurable Z) (hX : Measurable X)
    (iZ : Integrable Z P) (iX : Integrable X P) (iZX : Integrable (fun w => Z w * X w) P)
    (lawX : P.map X = gaussianReal 0 1)
    (rho : ℝ → ℝ → ℝ) (hr : ∀ t d, rho t d ∈ Icc (-1:ℝ) 1)
    (hjoint : ∀ t, ∀ _hi : P.real {w | Z w ≤ t} ∈ Ioo (0:ℝ) 1, ∀ d,
      P.real ({w | Z w ≤ t} ∩ {w | X w ≤ d}) =
        curve (score (P.real {w | Z w ≤ t})) d (rho t d)) :
    cov P Z X = ∫ t, if P.real {w | Z w ≤ t} ∈ Ioo (0:ℝ) 1 then
      pdf (score (P.real {w | Z w ≤ t})) * barRho (score (P.real {w | Z w ≤ t})) (rho t)
      else 0 := by
  rw [covariance_as_threshold_integral hZ hX iZ iX iZX, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  let A := {w | Z w ≤ t}
  change -cov P (A.indicator (fun _ => 1)) X = _
  have hA : MeasurableSet A := measurableSet_le hZ measurable_const
  by_cases hi : P.real A ∈ Ioo (0:ℝ) 1
  · rw [if_pos hi, local_covariance P A hA hX lawX _ (phi_score hi).symm _ (hr t) (hjoint t hi),neg_mul,neg_neg]
  · rw [if_neg hi]
    have hu : P.real A ≤ 1 := by simpa using (measureReal_mono (μ := P) (subset_univ A))
    rcases le_or_gt (P.real A) 0 with hzero|hp
    · have hz : P A = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hzero measureReal_nonneg)
      have he : ∀ᵐ w ∂P, w ∉ A := ae_iff.mpr (by simpa using hz)
      unfold cov
      rw [integral_congr_ae (g := fun _ => (0:ℝ)) (he.mono (fun w hw => by simp [indicator_of_not_mem hw])), integral_zero, neg_zero]
    · have hone : P.real A = 1 := hu.antisymm (le_of_not_gt fun h => hi ⟨hp,h⟩)
      have hcomp : P Aᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by
        rw [measureReal_compl hA,measureReal_univ_eq_one,hone,sub_self])
      have he : ∀ᵐ w ∂P, w ∈ A := ae_iff.mpr hcomp
      unfold cov
      rw [integral_congr_ae (g := fun w => X w - ∫ z, X z ∂P) (he.mono (fun w hw => by simp [indicator_of_mem hw])),
        integral_sub iX (integrable_const _), integral_const]
      simp

/-- The square-integrability condition on the outcome score in the paper
suffices for all the moments in the global formula. -/
theorem global_of_square_integrable {Z X : Ω → ℝ} (hZ : Measurable Z) (hX : Measurable X)
    (hZ2 : MemLp Z 2 P) (lawX : P.map X = gaussianReal 0 1)
    (rho : ℝ → ℝ → ℝ) (hr : ∀ t d, rho t d ∈ Icc (-1:ℝ) 1)
    (hjoint : ∀ t, ∀ _hi : P.real {w | Z w ≤ t} ∈ Ioo (0:ℝ) 1, ∀ d,
      P.real ({w | Z w ≤ t} ∩ {w | X w ≤ d}) =
        curve (score (P.real {w | Z w ≤ t})) d (rho t d)) :
    cov P Z X = ∫ t, if P.real {w | Z w ≤ t} ∈ Ioo (0:ℝ) 1 then
      pdf (score (P.real {w | Z w ≤ t})) * barRho (score (P.real {w | Z w ≤ t})) (rho t)
      else 0 := by
  have hX2 := memLp_two_of_standard_law P hX lawX
  exact global P hZ hX (hZ2.integrable (by norm_num)) (hX2.integrable (by norm_num))
    (hZ2.integrable_mul hX2) lawX rho hr hjoint

/-- When both scores are standard normal, integrating the local formula gives
expectation of the weighted local correlation evaluated at the outcome score. -/
theorem continuous_score_covariance {Z X : Ω → ℝ} (hZ : Measurable Z) (hX : Measurable X)
    (lawZ : P.map Z = gaussianReal 0 1) (lawX : P.map X = gaussianReal 0 1)
    (rho : ℝ → ℝ → ℝ) (hr : ∀ t d, rho t d ∈ Icc (-1:ℝ) 1)
    (hjoint : ∀ t d, P.real ({w | Z w ≤ t} ∩ {w | X w ≤ d}) = curve t d (rho t d)) :
    cov P Z X = ∫ w, barRho (Z w) (rho (Z w)) ∂P := by
  have hZ2 := memLp_two_of_standard_law P hZ lawZ
  have hX2 := memLp_two_of_standard_law P hX lawX
  have iZ := hZ2.integrable (by norm_num)
  have iX := hX2.integrable (by norm_num)
  have iZX := hZ2.integrable_mul hX2
  let H (t : ℝ) := cov P ({w | Z w ≤ t}.indicator (fun _ => 1)) X
  have Zmargin (t : ℝ) : P.real {w | Z w ≤ t} = Phi t := by
    rw [phi_eq_gaussian_probability, ← lawZ, Measure.real, Measure.real, Measure.map_apply hZ measurableSet_Iic]
    rfl
  have he (t : ℝ) : H t = -pdf t * barRho t (rho t) :=
    local_covariance P _ (measurableSet_le hZ measurable_const) hX lawX t (Zmargin t) _ (hr t) (hjoint t)
  have mH : Measurable H := by
    let k (p : ℝ × Ω) := (if Z p.2 ≤ p.1 then (1:ℝ) else 0) * (X p.2 - ∫ w, X w ∂P)
    have mk : Measurable k := (measurable_const.ite
      (measurableSet_le (hZ.comp measurable_snd) measurable_fst) measurable_const).mul
      ((hX.comp measurable_snd).sub measurable_const)
    exact (mk.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have mb : Measurable (fun t => barRho t (rho t)) := by
    have hh : (fun t => barRho t (rho t)) = (fun t => -(H t) / pdf t) := by
      funext t
      have hp : pdf t ≠ 0 := (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
      rw [he,neg_mul,neg_neg,mul_div_cancel_left₀ _ hp]
    rw [hh]
    exact mH.neg.div (measurable_gaussianPDFReal _ _)
  calc cov P Z X = -(∫ t, H t) := covariance_as_threshold_integral hZ hX iZ iX iZX
       _ = ∫ t, pdf t * barRho t (rho t) := by
         rw [← integral_neg]
         apply integral_congr_ae
         filter_upwards with t
         rw [he,neg_mul,neg_neg]
       _ = ∫ t, barRho t (rho t) ∂gaussianReal 0 1 := by
         rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
         rfl
       _ = ∫ w, barRho (Z w) (rho (Z w)) ∂P := by
         rw [←lawZ, integral_map hZ.aemeasurable mb.aestronglyMeasurable]

end DRSelection.GaussianCovariance
