import GenericMLGaussian.MatrixStudentization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Uniform bounds for the actual population coefficient and studentization
operators. Compactness supplies constants depending only on the dimension and
the lower quadratic-form and upper entry bounds. -/
open MeasureTheory Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace GenericML.GaussianOLS
open GenericML.MatrixStudentization
noncomputable section

/-- The inverse Gram, inverse sandwich root and their product are uniformly
bounded on a fixed class of well-conditioned population Grams and meats. -/
theorem populationOperatorBounds (d : ℕ) (C c : ℝ) (hc : 0<c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ (conditioned d C c) ×ˢ (conditioned d C c),
      ‖toEuclideanCLM (𝕜:=ℝ) u.1⁻¹‖ ≤ L ∧
      ‖toEuclideanCLM (𝕜:=ℝ) (invRoot (sandwich u))‖ ≤ L ∧
      ‖toEuclideanCLM (𝕜:=ℝ) (multiplier u)‖ ≤ L := by
  let K := (conditioned d C c) ×ˢ (conditioned d C c)
  have comp : IsCompact K := (compact_conditioned C c).prod (compact_conditioned C c)
  have iQ : ContinuousOn (fun u : Mat d × Mat d => u.1⁻¹) K := by
    intro u hu
    exact ((matrixInverse_continuousAt _ (posDef_of_conditioned hc hu.1).det_pos.ne').comp continuous_fst.continuousAt).continuousWithinAt
  have iV : ContinuousOn (fun u : Mat d × Mat d => invRoot (sandwich u)) K := by
    intro u hu
    have hQ := posDef_of_conditioned hc hu.1
    have hJ := posDef_of_conditioned hc hu.2
    exact (invRoot_continuousWithinAt _ (sandwich_pd u hQ hJ)).comp
      (sandwich_ca u hQ).continuousWithinAt (fun v hv => sandwich_psd v (posDef_of_conditioned hc hv.2).posSemidef)
  have iA : ContinuousOn multiplier K := by
    intro u hu
    exact (multiplier_cwa u (posDef_of_conditioned hc hu.1) (posDef_of_conditioned hc hu.2)).mono
      (fun v hv => (posDef_of_conditioned hc hv.2).posSemidef)
  obtain ⟨L,bound⟩ := comp.bddAbove_image (iQ.norm.add iV.norm |>.add iA.norm)
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro u hu
  have b := bound (mem_image_of_mem _ hu)
  change ‖u.1⁻¹‖ + ‖invRoot (sandwich u)‖ + ‖multiplier u‖ ≤ L at b
  have lm := le_max_right 0 L
  change ‖u.1⁻¹‖ ≤ max 0 L ∧ ‖invRoot (sandwich u)‖ ≤ max 0 L ∧ ‖multiplier u‖ ≤ max 0 L
  constructor
  · linarith [norm_nonneg (invRoot (sandwich u)),norm_nonneg (multiplier u)]
  constructor
  · linarith [norm_nonneg u.1⁻¹, norm_nonneg (multiplier u)]
  · linarith [norm_nonneg u.1⁻¹, norm_nonneg (invRoot (sandwich u))]

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [CompleteSpace E] in
/-- The normal-equation coefficient uses the actual population right-hand
side E[Y X]. Uniform moments yield a uniform operator norm for its prediction
functional via the norm bound on the population inverse Gram. -/
theorem populationCoefficientBound (B : E →L[ℝ] E) (y : Ω → ℝ) (x : Ω → E)
    {L p C : ℝ} (bB : ‖B‖ ≤ L) (hp : 2≤p)
    (my : AEStronglyMeasurable y μ) (mx : AEStronglyMeasurable x μ)
    (iy : Integrable (fun w => |y w|^p) μ) (ix : Integrable (fun w => ‖x w‖^p) μ)
    (moment : (∫ w, |y w|^p ∂μ) + (∫ w, ‖x w‖^p ∂μ) ≤ C) :
    ‖innerSL ℝ (B (∫ w, y w • x w ∂μ))‖ ≤ L*(1+C) := by
  let maj := fun w => 1+|y w|^p+‖x w‖^p
  have iM : Integrable maj μ := ((integrable_const _).add iy).add ix
  have major (w : Ω) : ‖y w • x w‖ ≤ maj w := by
    let m := max |y w| ‖x w‖
    have hn : 0≤m := (norm_nonneg _).trans (le_max_right _ _)
    have first := mul_le_mul (le_max_left |y w| ‖x w‖) (le_max_right |y w| ‖x w‖) (norm_nonneg _) hn
    rw [norm_smul,Real.norm_eq_abs]
    apply first.trans
    change m*m ≤ 1+|y w|^p+‖x w‖^p
    by_cases hm : m≤1
    · have mm : m*m≤1 := by simpa using mul_le_mul hm hm hn zero_le_one
      linarith [Real.rpow_nonneg (abs_nonneg (y w)) p,Real.rpow_nonneg (norm_nonneg (x w)) p]
    · have mm := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hm) hp
      rw [Real.rpow_two] at mm
      rcases le_total |y w| ‖x w‖ with h|h
      · rw [show m=‖x w‖ from max_eq_right h] at mm ⊢
        nlinarith [Real.rpow_nonneg (abs_nonneg (y w)) p]
      · rw [show m=|y w| from max_eq_left h] at mm ⊢
        nlinarith [Real.rpow_nonneg (norm_nonneg (x w)) p]
  have iZ : Integrable (fun w => y w • x w) μ := iM.mono' (my.smul mx) (.of_forall major)
  have bound := (norm_integral_le_integral_norm (fun w => y w • x w)).trans (integral_mono iZ.norm iM major)
  have im : (∫ w,maj w ∂μ) ≤ 1+C := by
    change (∫ w,1+|y w|^p+‖x w‖^p ∂μ) ≤ _
    have i1 : Integrable (fun w => 1+|y w|^p) μ := (integrable_const _).add iy
    rw [integral_add i1 ix,integral_add (integrable_const _) iy]
    simpa [add_assoc] using moment
  rw [innerSL_apply_norm]
  exact (B.le_opNorm _).trans (mul_le_mul bB (bound.trans im) (norm_nonneg _) ((norm_nonneg _).trans bB))

omit [IsProbabilityMeasure μ] in
/-- A Gram or meat matrix is quantitatively well-conditioned when the
quadratic form has a lower bound and its generating vector has a bounded
second moment. The bound on matrix coordinates is derived here. -/
theorem secondMatrixConditioned {d : ℕ} (x : Ω → EuclideanSpace ℝ (Fin d))
    (mx : ∀ i, AEStronglyMeasurable (fun w => x w i) μ)
    (i2 : Integrable (fun w => ‖x w‖^2) μ) {C c : ℝ}
    (h2 : (∫ w,‖x w‖^2 ∂μ) ≤ C)
    (low : ∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤
      dotProduct (star v) ((fun i j => ∫ w, x w i*x w j ∂μ) *ᵥ v)) :
    (fun i j => ∫ w, x w i*x w j ∂μ) ∈ conditioned d C c := by
  let Q : Mat d := fun i j => ∫ w,x w i*x w j ∂μ
  have bound (i j : Fin d) : |Q i j| ≤ C := by
    have point (w : Ω) : ‖x w i*x w j‖ ≤ ‖x w‖^2 := by
      rw [norm_mul, sq]
      exact mul_le_mul (PiLp.norm_apply_le (x w) i) (PiLp.norm_apply_le (x w) j)
        (norm_nonneg _) (norm_nonneg _)
    have ii := i2.mono' ((mx i).mul (mx j)) (.of_forall point)
    exact (norm_integral_le_integral_norm (fun w => x w i*x w j)).trans
      ((integral_mono ii.norm i2 point).trans h2)
  constructor
  · intro i _ j _
    exact abs_le.mp (bound i j)
  · constructor
    · ext i j
      change star (Q j i) = Q i j
      simp [Q,mul_comm]
    · exact low

end
end GenericML.GaussianOLS
