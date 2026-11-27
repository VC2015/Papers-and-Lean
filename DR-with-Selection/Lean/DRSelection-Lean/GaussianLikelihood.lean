import ThreePartials
import Plackett
import GaussianCutoffs
import GaussianCells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The two probit probabilities and the two selected Gaussian cells in
Section D are strictly positive smooth functions of their linear indices.
We obtain joint smoothness from the verified Gaussian coordinate derivatives
and Plackett's identity. The Fisher link keeps the correlation in the open
interval at every finite predictor. -/
open Set
open scoped ContDiff
open DRSelection.Gaussian DRSelection.Gaussian.Plackett
noncomputable section
namespace DRSelection.Model

theorem tanh_interior (s : ℝ) : |Real.tanh s| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (Real.cosh_pos _),
    div_lt_one (Real.cosh_pos _),abs_lt]
  refine ⟨?_,Real.sinh_lt_cosh _⟩
  linarith [Real.cosh_add_sinh s,Real.exp_pos s]

theorem smooth_tanh : ContDiff ℝ ∞ Real.tanh := by
  simp_rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from
    funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem smooth_phi : ContDiff ℝ ∞ Phi := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun x => (hasDerivAt_phi x).differentiableAt,?_⟩
  rw [show deriv Phi = pdf from funext fun x => (hasDerivAt_phi x).deriv]
  have pdf_eq : pdf = fun x : ℝ => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) := by
    ext; simp [pdf,ProbabilityTheory.gaussianPDFReal]
  rw [pdf_eq]
  apply contDiff_const.mul
  apply Real.contDiff_exp.comp
  exact ((contDiff_id.pow 2).neg).div_const 2

private theorem smooth_pdf : ContDiff ℝ ∞ pdf := by
  rw [← show deriv Phi = pdf from funext fun x => (hasDerivAt_phi x).deriv]
  exact (contDiff_infty_iff_deriv.mp smooth_phi).2

/-- The upper selected cell, in outcome, selection and sorting index order. -/
noncomputable def upperCell (x : Index) := curve x.1 x.2.1 (Real.tanh x.2.2)

theorem smooth_upperCell : ContDiff ℝ ∞ upperCell := by
  have M : ContDiff ℝ ∞ (fun x : Index => x.1) := contDiff_fst
  have C : ContDiff ℝ ∞ (fun x : Index => x.2.1) := contDiff_fst.comp contDiff_snd
  have S : ContDiff ℝ ∞ (fun x : Index => x.2.2) := contDiff_snd.comp contDiff_snd
  let r := fun x : Index => Real.tanh x.2.2
  have R : ContDiff ℝ ∞ r := smooth_tanh.comp S
  have T : ContDiff ℝ ∞ (fun x => scale (r x)) :=
    (contDiff_const.sub (R.pow 2)).sqrt fun x => (Real.sqrt_pos.mp (scale_pos (tanh_interior _))).ne'
  have den (x : Index) : scale (r x) ≠ 0 := (scale_pos (tanh_interior _)).ne'
  have I₁ : ContDiff ℝ ∞ (fun x => idx x.1 x.2.1 (r x)) := (M.sub (R.mul C)).div T den
  have I₂ : ContDiff ℝ ∞ (fun x => idx x.2.1 x.1 (r x)) := (C.sub (R.mul M)).div T den
  have J : ContDiff ℝ ∞ (fun x => jointPdf x.1 x.2.1 (r x)) :=
    ((smooth_pdf.comp C).mul (smooth_pdf.comp I₁)).div T den
  apply contDiff_three ((smooth_pdf.comp M).mul (smooth_phi.comp I₂))
    ((smooth_pdf.comp C).mul (smooth_phi.comp I₁))
    (J.mul ((contDiff_infty_iff_deriv.mp smooth_tanh).2.comp S))
  · intro m c s; exact outcome_cutoff_deriv m c _ (tanh_interior s)
  · intro m c s; exact selection_cutoff_deriv m c _ (tanh_interior s)
  · intro m c s
    exact (curve_hasDerivAt m c _ (tanh_interior s)).comp s
      ((contDiff_infty_iff_deriv.mp smooth_tanh).1 s).hasDerivAt

abbrev Cell := Fin 4
namespace Cell
noncomputable abbrev selected : Cell := 0
noncomputable abbrev unselected : Cell := 1
noncomputable abbrev below : Cell := 2
noncomputable abbrev above : Cell := 3
end Cell

/-- The below-threshold probability is the reflected Gaussian orthant. -/
noncomputable def probability (k : Cell) (x : Index) : ℝ :=
  if k = Cell.selected then Phi x.2.1 else if k = Cell.unselected then 1-Phi x.2.1
  else if k = Cell.below then Phi x.2.1 - upperCell x else upperCell x

theorem below_formula (x : Index) :
    probability .below x = curve (-x.1) x.2.1 (-Real.tanh x.2.2) :=
  (curve_reflect_outcome x.1 x.2.1 _ (tanh_interior _)).symm

theorem probability_pos (k : Cell) (x : Index) : 0 < probability k x := by
  have h := strict_cells (m:=x.1) (c:=x.2.1) (d:=x.2.1+1) (tanh_interior x.2.2) (by linarith)
  fin_cases k
  · exact (phi_strict_bounds _).1
  · exact sub_pos.mpr (phi_strict_bounds _).2
  · exact sub_pos.mpr h.2.1
  · exact h.1

theorem smooth_probability (k : Cell) : ContDiff ℝ ∞ (probability k) := by
  have h : ContDiff ℝ ∞ (fun x : Index => Phi x.2.1) := smooth_phi.comp (contDiff_fst.comp contDiff_snd)
  fin_cases k
  · exact h
  · exact contDiff_const.sub h
  · exact h.sub smooth_upperCell
  · exact smooth_upperCell

noncomputable def logProbability (k : Cell) (x : Index) := Real.log (probability k x)

theorem smooth_logProbability (k : Cell) : ContDiff ℝ ∞ (logProbability k) :=
  (smooth_probability k).log fun x => (probability_pos k x).ne'

end DRSelection.Model
