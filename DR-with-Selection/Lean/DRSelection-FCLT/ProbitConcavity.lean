import GaussianLikelihood
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Extrema

/-! Concavity of the first-stage likelihood follows from log concavity of
the normal cdf. For each fixed cutoff x, the derivative of φ(t)+xΦ(t) is
(x−t)φ(t), so its limit at minus infinity gives the needed Mills bound. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Gaussian DRSelection.Gaussian.Plackett
open scoped Topology
noncomputable section
namespace DRSelection.Selection

private theorem pdf_at_bot : Tendsto pdf atBot (𝓝 (0:ℝ)) := by
  have formula : pdf = fun x : ℝ => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) := by
    ext x
    simp [pdf,gaussianPDFReal,div_eq_mul_inv]
  rw [formula]
  have sq : Tendsto (fun x : ℝ => x^2) atBot atTop := by
    have h := (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def,neg_sq] using h
  have h := Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp sq).atBot_div_const (by norm_num : (0:ℝ)<2))
  simpa only [mul_zero] using h.const_mul ((Real.sqrt (2*Real.pi))⁻¹)

theorem normal_mills (x : ℝ) : 0 ≤ pdf x + x*Phi x := by
  let H := fun t : ℝ => pdf t + x*Phi t
  have hd (t : ℝ) : HasDerivAt H ((x-t)*pdf t) t :=
    ((hasDerivAt_pdf t).add ((hasDerivAt_phi t).const_mul x)).congr_deriv (by ring)
  have mono : MonotoneOn H (Iic x) :=
    monotoneOn_of_deriv_nonneg (convex_Iic x) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
        rw [(hd t).deriv]
        exact mul_nonneg (sub_nonneg.mpr (show t ∈ Iic x from interior_subset ht)) (gaussianPDFReal_nonneg _ _ _))
  have lim : Tendsto H atBot (𝓝 0) := by
    simpa only [mul_zero,add_zero] using pdf_at_bot.add (phi_atBot.const_mul x)
  exact le_of_tendsto lim ((eventually_le_atBot x).mono fun t ht => mono ht (mem_Iic.mpr (le_refl x)) ht)

theorem concave_logPhi : ConcaveOn ℝ univ (fun x => Real.log (Phi x)) := by
  let f := fun x : ℝ => Real.log (Phi x)
  let g := fun x : ℝ => pdf x / Phi x
  let h := fun x : ℝ => (-pdf x*(pdf x+x*Phi x))/(Phi x)^2
  have dg (x : ℝ) : HasDerivAt f (g x) x := (hasDerivAt_phi x).log (phi_strict_bounds x).1.ne'
  have dh (x : ℝ) : HasDerivAt g (h x) x :=
    ((hasDerivAt_pdf x).div (hasDerivAt_phi x) (phi_strict_bounds x).1.ne').congr_deriv (by dsimp [h]; ring)
  apply concaveOn_of_hasDerivWithinAt2_nonpos convex_univ (fun x _ => (dg x).continuousAt.continuousWithinAt)
    (fun x _ => (dg x).hasDerivWithinAt) (fun x _ => (dh x).hasDerivWithinAt)
  intro x _
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (gaussianPDFReal_nonneg _ _ _)) (normal_mills x)) (sq_nonneg _)

end DRSelection.Selection
