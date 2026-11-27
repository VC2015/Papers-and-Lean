import PlackettPointwise
import GaussianEnvelope
open MeasureTheory ProbabilityTheory
noncomputable section
namespace DRSelection.Gaussian.Plackett

/-- Differentiation in correlation is locally dominated by a linear function of
the absolute selection score times its Gaussian density. -/
theorem local_dominated (m r : ℝ) (hr : |r| < 1) :
    ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ t ∈ Metric.ball r ε, |t| < 1 ∧ ∀ v, ‖dIntegrand m v t‖ ≤ g v := by
  let cap := (Real.sqrt (2 * Real.pi))⁻¹
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  let q := (1+|r|)/2
  let s := scale q
  have hq : |r| < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hq0 := (abs_nonneg r).trans_lt hq
  have hs : 0 < s := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1+q by linarith)]
  let C := cap / s^3
  refine ⟨q-|r|,sub_pos.mpr hq,fun v => (pdf v * |m| + pdf v * |v|) * C,?_,?_⟩
  · exact (((integrable_gaussianPDFReal 0 1).mul_const |m|).add integrable_pdf_mul_abs).mul_const C
  intro t ht
  have hd : |t-r| < q-|r| := by simpa only [Metric.mem_ball,Real.dist_eq] using ht
  have hqt : |t| < q := by
    have htri := abs_add_le (t-r) r
    rw [sub_add_cancel] at htri
    linarith
  refine ⟨hqt.trans hq1,?_⟩
  have hscale : s ≤ scale t := by
    apply Real.sqrt_le_sqrt
    have hsq := sq_le_sq' (abs_lt.mp hqt).1.le (abs_lt.mp hqt).2.le
    nlinarith
  have htpos := hs.trans_le hscale
  intro v
  have hnum : |t*m-v| ≤ |m|+|v| := calc
    _ ≤ |t*m| + |v| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (t*m) (-v)
    _ ≤ _ := by rw [abs_mul]; nlinarith [mul_nonneg (sub_nonneg.mpr (hqt.trans hq1).le) (abs_nonneg m)]
  have hpdf (x : ℝ) : 0 ≤ pdf x := gaussianPDFReal_nonneg _ _ _
  have habs : |t*m-v|/scale t^3 ≤ (|m|+|v|)/s^3 :=
    div_le_div₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hnum (pow_pos hs _) (pow_le_pow_left₀ hs.le hscale _)
  rw [Real.norm_eq_abs]
  unfold dIntegrand
  rw [abs_mul,abs_mul,abs_of_nonneg (hpdf v),abs_of_nonneg (hpdf _),
    abs_div,abs_of_pos (pow_pos htpos 3)]
  calc
    _ ≤ (pdf v * cap) * ((|m|+|v|)/s^3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pdf_le_inv_sqrt_two_pi _) (hpdf _)) habs
        (div_nonneg (abs_nonneg _) (pow_nonneg htpos.le _)) (mul_nonneg (hpdf _) hcap)
    _ = _ := by dsimp [C]; ring

end DRSelection.Gaussian.Plackett
