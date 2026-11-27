import MarkedMultiplierFCLT
import MarkedThresholdGridCLT

open MeasureTheory ProbabilityTheory Filter Set Matrix
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.Empirical DRSelection.CLT
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

private theorem integral_centered_mul {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (f g : S → ℝ) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, (f x - ∫ s, f s ∂P) * (g x - ∫ s, g s ∂P) ∂P) =
       (∫ x, f x * g x ∂P) - (∫ s, f s ∂P)*(∫ s, g s ∂P) := by
  let a := ∫ s, f s ∂P
  let b := ∫ s, g s ∂P
  have hF := hf.integrable (by norm_num)
  have hG := hg.integrable (by norm_num)
  have hFG : Integrable (fun x => f x * g x) P := hf.integrable_mul hg
  have eq (x : S) : (f x-a)*(g x-b) = ((f x*g x-f x*b)-a*g x)+a*b := by ring
  change (∫ x, (f x-a)*(g x-b) ∂P) = _
  simp_rw [eq]
  have i1 : Integrable (fun x => f x*g x-f x*b) P := hFG.sub (hF.mul_const b)
  have i2 : Integrable (fun x => f x*g x-f x*b-a*g x) P := i1.sub (hG.const_mul a)
  rw [integral_add i2 (integrable_const (a*b)),
    integral_sub i1 (hG.const_mul a),integral_sub hFG (hF.mul_const b),
    integral_mul_const, integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  dsimp [a,b]; ring

private theorem equal_root_laws {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (heq : A=B) :
    gridGaussianLaw hA.sqrt = gridGaussianLaw hB.sqrt := by
  subst B
  rfl

set_option maxHeartbeats 400000 in
/-- The centered second moments defining the empirical Gaussian target equal
the uncentered-product covariance expression defining the multiplier target. -/
theorem common_grid_covariance {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (Y b : S → ℝ) (hY : Measurable Y) (mb : Measurable b) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ s, |b s| ≤ B)
    (m : ℕ) : ∃ hV : Matrix.PosSemidef (popCov P (gridMarked Y b m)),
      (markedGridGaussian P Y b hY mb hB hb (fun j => (node m j).val.val) : Measure _) = gridGaussianLaw hV.sqrt := by
  let t := fun j => (node m j).val.val
  let r := markedRow P Y b t
  let M := gridMoment (P.map r)
  have hm : Measurable r := measurable_markedRow P Y b hY mb t
  let hM : M.PosSemidef := gridMoment_psd (P.map r) (markedRow_L2 P Y b hY mb hB hb t)
  let f := gridMarked Y b m
  have hf (j) : MemLp (f j) 2 P := by
    apply MemLp.of_bound (mb.ite (measurableSet_le hY (measurable_const (a := t j))) measurable_const).aestronglyMeasurable B
    filter_upwards with s
    change ‖if Y s ≤ t j then b s else 0‖ ≤ B
    split_ifs <;> simp [Real.norm_eq_abs,hb,hB]
  have he (j) : (Y ⁻¹' Iic (t j)).indicator b = f j := by
    funext s
    by_cases h : Y s ≤ t j
    · exact (indicator_of_mem (show s ∈ Y ⁻¹' Iic (t j) from h) b).trans (if_pos h).symm
    · exact (indicator_of_not_mem (show s ∉ Y ⁻¹' Iic (t j) from h) b).trans (if_neg h).symm
  have eq : M = popCov P f := by
    funext j l
    change (∫ x, x j * x l ∂P.map r) = _
    rw [integral_map hm.aemeasurable ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable]
    simp only [r,markedRow,centeredCell,he]
    exact integral_centered_mul P (f j) (f l) (hf j) (hf l)
  let hv : Matrix.PosSemidef (popCov P f) := eq ▸ hM
  refine ⟨hv,?_⟩
  unfold markedGridGaussian populationGaussian
  exact equal_root_laws hM hv eq

end DRSelection.ThresholdLimit
