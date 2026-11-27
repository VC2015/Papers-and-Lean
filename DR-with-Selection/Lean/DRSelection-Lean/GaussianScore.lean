import GaussianCutoffs
import Plackett
import GaussianRepresentation
import ScoreDerivatives

/-! Specialize the directional likelihood and cross-Hessian identities to the
Gaussian selection model at finite cutoffs and interior correlation. -/
open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace DRSelection.Gaussian.Plackett

private theorem phi_interior (c : ℝ) : Phi c ∈ Ioo (0:ℝ) 1 :=
  ⟨(phi_mem_unit (c-1)).1.trans_lt (phi_strictMono (by linarith)),
    (phi_strictMono (show c < c+1 by linarith)).trans_le (phi_mem_unit (c+1)).2⟩

theorem selected_cells_positive (m c r : ℝ) (hr : |r|<1) :
    0 < curve m c r ∧ curve m c r < Phi c := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hr
  have hr' : r ∈ Icc (-1:ℝ) 1 := ⟨lo.le,hi.le⟩
  have a := curve_strictMonoOn m c (show -1 ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) hr' lo
  have b := curve_strictMonoOn m c hr' (show 1 ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) hi
  rw [curve_neg_one] at a
  rw [curve_one] at b
  exact ⟨(le_max_left _ _).trans_lt a, b.trans_le (min_le_right _ _)⟩

/-- The first-step log likelihood gives the probit score evaluated at the
selection index. This formula requires only a finite, real-valued index. -/
theorem gaussian_first_score (D c : ℝ) :
    HasDerivAt (fun t => D*Real.log (Phi t)+(1-D)*Real.log (1-Phi t))
      (pdf c/(Phi c*(1-Phi c))*(D-Phi c)) c :=
  DRSelection.ScoreDerivatives.firstScore D (hasDerivAt_phi c) (phi_interior c).1 (phi_interior c).2

/-- The below-cell mass is evaluated at the negative wage index. -/
theorem gaussian_outcome_score (D I b c r : ℝ) (hr : |r|<1) :
    let q := curve (-b) c r
    let u := pdf (-b) * Phi (idx c (-b) r)
    HasDerivAt (fun t => D*(I*Real.log (curve (-t) c r) +
        (1-I)*Real.log (Phi c - curve (-t) c r)))
      (D*(q-Phi c*I)*(u/(q*(Phi c-q)))) b := by
  dsimp only
  obtain ⟨hlo,hhi⟩ := selected_cells_positive (-b) c r hr
  apply DRSelection.ScoreDerivatives.secondScore (q:=fun t => curve (-t) c r) D I (Phi c) _ hlo hhi
  simpa [Function.comp_def] using (outcome_cutoff_deriv (-b) c r hr).comp b (hasDerivAt_id b).neg

/-- Composition with the negative sorting link gives the factor ρ′ that
appears in the sorting row of the second-step score. -/
theorem gaussian_sorting_score (D I m c t : ℝ) {ρ : ℝ → ℝ} {ρ' : ℝ}
    (hρ : HasDerivAt ρ ρ' t) (hr : |ρ t| < 1) :
    let q := curve m c (-ρ t)
    let v := jointPdf m c (-ρ t)
    HasDerivAt (fun s => D*(I*Real.log (curve m c (-ρ s)) +
        (1-I)*Real.log (Phi c - curve m c (-ρ s))))
      (D*(q-Phi c*I)*((v*ρ')/(q*(Phi c-q)))) t := by
  dsimp only
  have hi : |-(ρ t)| < 1 := by simpa using hr
  obtain ⟨hlo,hhi⟩ := selected_cells_positive m c (-ρ t) hi
  apply DRSelection.ScoreDerivatives.secondScore (q:=fun s => curve m c (-ρ s)) D I (Phi c) _ hlo hhi
  simpa [Function.comp_def] using (curve_hasDerivAt m c (-ρ t) hi).comp t hρ.neg

/-- Differentiating the conditional mean second-step score in the first-step
index at truth eliminates the derivative of its weight. The two terms use
the actual Gaussian marginal and cutoff derivatives. -/
theorem gaussian_cross_hessian (m c r : ℝ) {G : ℝ → ℝ} {dG : ℝ}
    (hr : |r|<1) (hG : HasDerivAt G dG c) :
    HasDerivAt (fun t => (Phi c * curve m t r - Phi t * curve m c r)*G t)
      ((Phi c*(pdf c * Phi (idx m c r))-pdf c*curve m c r)*G c) c :=
  DRSelection.ScoreDerivatives.trueCrossHessian (p:=Phi) (q:=fun t => curve m t r)
    (hasDerivAt_phi c) (selection_cutoff_deriv m c r hr) hG

/-- The row-specific score weights expressed through Gaussian density and
distribution functions. The sorting row also carries the link slope. -/
def wageWeight (m c r : ℝ) :=
  pdf m * Phi (idx c m r) / (curve m c r * (Phi c-curve m c r))

def sortingWeight (m c r slope : ℝ) :=
  slope * jointPdf m c r / (curve m c r * (Phi c-curve m c r))

private theorem denom_differentiable (m c r : ℝ) (hr : |r| < 1) :
    DifferentiableAt ℝ (fun t => curve m t r * (Phi t-curve m t r)) c := by
  have hq := (selection_cutoff_deriv m c r hr).differentiableAt
  exact hq.mul ((hasDerivAt_phi c).differentiableAt.sub hq)

private theorem denom_ne_zero (m c r : ℝ) (hr : |r| < 1) :
    curve m c r * (Phi c-curve m c r) ≠ 0 := by
  obtain ⟨hq,hp⟩ := selected_cells_positive m c r hr
  exact mul_ne_zero hq.ne' (sub_pos.mpr hp).ne'

theorem gaussian_wage_cross_hessian (m c r : ℝ) (hr : |r|<1) :
    let G := fun t => wageWeight m t r
    HasDerivAt (fun t => (Phi c * curve m t r - Phi t * curve m c r)*G t)
      ((Phi c*(pdf c * Phi (idx m c r))-pdf c*curve m c r)*G c) c := by
  have hi : HasDerivAt (fun t => idx t m r) (1/scale r) c := by
    simpa [idx] using (((hasDerivAt_id c).sub_const (r*m)).div_const (scale r))
  have hn := (((hasDerivAt_phi _).comp c hi).const_mul (pdf m)).differentiableAt
  have hweight : DifferentiableAt ℝ (fun t => wageWeight m t r) c :=
    hn.div (denom_differentiable m c r hr) (denom_ne_zero m c r hr)
  exact gaussian_cross_hessian m c r hr hweight.hasDerivAt

theorem gaussian_sorting_cross_hessian (m c r slope : ℝ) (hr : |r|<1) :
    let G := fun t => sortingWeight m t r slope
    HasDerivAt (fun t => (Phi c * curve m t r - Phi t * curve m c r)*G t)
      ((Phi c*(pdf c * Phi (idx m c r))-pdf c*curve m c r)*G c) c := by
  have hweight : DifferentiableAt ℝ (fun t => sortingWeight m t r slope) c :=
    ((coordinate_density_deriv m c r hr).const_mul slope).differentiableAt.div
      (denom_differentiable m c r hr) (denom_ne_zero m c r hr)
  exact gaussian_cross_hessian m c r hr hweight.hasDerivAt

end DRSelection.Gaussian.Plackett
