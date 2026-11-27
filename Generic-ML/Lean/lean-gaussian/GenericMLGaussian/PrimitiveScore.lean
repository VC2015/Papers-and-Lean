import GenericMLGaussian.GramBounds
import GenericMLGaussian.ScoreMoment

/-! From the moment assumptions and the two lower quadratic-form bounds in
D.1 to a uniform (2+η)-moment for the actual whitened OLS residualScore score. -/
open MeasureTheory Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace GenericML.GaussianOLS
open GenericML.MatrixStudentization GenericML.GaussianOLSScoreMoment
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem normSqBound {E : Type*} [NormedAddCommGroup E] (x : Ω → E) {p C : ℝ}
    (hp : 2≤p) (mx : AEStronglyMeasurable x μ)
    (ix : Integrable (fun w => ‖x w‖^p) μ) (b : (∫ w,‖x w‖^p ∂μ) ≤ C) :
    Integrable (fun w => ‖x w‖^2) μ ∧ (∫ w,‖x w‖^2 ∂μ) ≤ 1+C := by
  have dom (w : Ω) : ‖x w‖^2 ≤ 1+‖x w‖^p := by
    by_cases h : ‖x w‖ ≤ 1
    · have one := pow_le_pow_left₀ (norm_nonneg (x w)) h 2
      rw [one_pow] at one
      linarith [Real.rpow_nonneg (norm_nonneg (x w)) p]
    · have hi := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp
      rw [Real.rpow_two] at hi
      linarith
  have iM : Integrable (fun w => 1+‖x w‖^p) μ := (integrable_const _).add ix
  have i2 := iM.mono' (mx.norm.pow 2) (.of_forall (fun w => by simpa [Real.norm_eq_abs] using dom w))
  have lim := integral_mono i2 iM dom
  rw [integral_add (integrable_const _) ix] at lim
  simp only [integral_const,probReal_univ,one_smul] at lim
  change (∫ w, ‖x w‖^2 ∂μ) ≤ 1 + ∫ w, ‖x w‖^p ∂μ at lim
  exact ⟨i2, by linarith⟩

abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
def second (x : Ω → Eucl d) : Mat d := fun i j => ∫ w,x w i*x w j ∂μ
def betaForm (Q : Mat d) (y : Ω→ℝ) (x : Ω→Eucl d) :=
  innerSL ℝ ((toEuclideanCLM (𝕜:=ℝ) Q⁻¹) (∫ w, y w • x w ∂μ))
def residualScore (y : Ω→ℝ) (x : Ω→Eucl d) (w : Ω) :=
  (y w-betaForm μ (second μ x) y x (x w)) • x w
def whiteInfluence (y : Ω→ℝ) (x : Ω→Eucl d) (w : Ω) :=
  toEuclideanCLM (𝕜:=ℝ) (multiplier (second μ x,second μ (residualScore μ y x))) (residualScore μ y x w)

omit [IsProbabilityMeasure μ] in
private theorem coordMeas {d} {x : Ω → Eucl d} (m : AEStronglyMeasurable x μ) (i) :
    AEStronglyMeasurable (fun w => x w i) μ :=
  (PiLp.continuous_apply (p:=2) (β:=fun _ : Fin d => ℝ) i).comp_aestronglyMeasurable m

/-- The constant is selected before the row law or the particular learned
regression is chosen; both may vary with n. The score is built with the
population OLS coefficient and its full sandwich standardizer. -/
theorem uniformPrimitiveScoreMoment (d : ℕ) {C c δ η : ℝ} (hc : 0<c)
    (_hC : 0≤C) (hη : 0≤η) (hδ : 2*η≤δ) :
    ∃ M : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (y : Ω → ℝ) (x : Ω → Eucl d),
      AEStronglyMeasurable y μ → AEStronglyMeasurable x μ →
      Integrable (fun w => |y w|^((4:ℝ)+δ)) μ →
      Integrable (fun w => ‖x w‖^((4:ℝ)+δ)) μ →
      ((∫ w, |y w|^((4:ℝ)+δ) ∂μ) + (∫ w, ‖x w‖^((4:ℝ)+δ) ∂μ) ≤ C) →
      (∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤ dotProduct (star v) ((second μ x) *ᵥ v)) →
      (∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤ dotProduct (star v) ((second μ (residualScore μ y x)) *ᵥ v)) →
      Integrable (fun w => ‖whiteInfluence μ y x w‖^((2:ℝ)+η)) μ ∧
      (∫ w, ‖whiteInfluence μ y x w‖^((2:ℝ)+η) ∂μ) ≤ M := by
  obtain ⟨L,L0,hL⟩ := populationOperatorBounds d (1+C) c hc
  let b := L*(1+C)
  let Cj := (1+b)^((2:ℝ)+0)*(1+C)
  let Cmax := max (1+C) Cj
  obtain ⟨a,a0,ha⟩ := populationOperatorBounds d Cmax c hc
  refine ⟨(a*(1+b))^((2:ℝ)+η)*(1+C),?_⟩
  intro Ω _ μ _ y x my mx iy ix moment gram meat
  let Q := second μ x
  let B := betaForm μ Q y x
  let J := second μ (residualScore μ y x)
  have gm : 0 ≤ ∫ w, |y w|^((4:ℝ)+δ) ∂μ := integral_nonneg (fun w => Real.rpow_nonneg (abs_nonneg (y w)) (4+δ))
  obtain ⟨iX,bX⟩ := normSqBound μ x (show 2≤(4:ℝ)+δ by linarith) mx ix (show _≤C by linarith)
  have hQ : Q ∈ conditioned d (1+C) c :=
    secondMatrixConditioned μ x (coordMeas μ mx) iX bX gram
  have lQ := (hL (Q,Q) ⟨hQ,hQ⟩).1
  have bβ : ‖B‖ ≤ b :=
    populationCoefficientBound μ _ y x lQ (by linarith : 2≤(4:ℝ)+δ) my mx iy ix moment
  have mU : AEStronglyMeasurable (residualScore μ y x) μ :=
    (my.sub (B.continuous.comp_aestronglyMeasurable mx)).smul mx
  obtain ⟨iU,bU⟩ := standardizedScoreMoment μ (ContinuousLinearMap.id ℝ _) B y x
    (a:=1) (b:=b) (η:=0) (δ:=δ) ContinuousLinearMap.norm_id_le bβ le_rfl (by linarith) my mx iy ix moment
  have iU' : Integrable (fun w => ‖residualScore μ y x w‖^2) μ := by
    simpa only [add_zero,Real.rpow_two,residualScore,B,Q,standardizedScore,ContinuousLinearMap.id_apply] using iU
  have bU' : (∫ w, ‖residualScore μ y x w‖^2 ∂μ) ≤ Cj := by
    simpa only [Cj,add_zero,Real.rpow_two,one_mul,residualScore,B,Q,standardizedScore,ContinuousLinearMap.id_apply] using bU
  have hQ' : Q ∈ conditioned d Cmax c :=
    secondMatrixConditioned μ x (coordMeas μ mx) iX (bX.trans (le_max_left _ _)) gram
  have hJ : J ∈ conditioned d Cmax c := secondMatrixConditioned μ _ (coordMeas μ mU) iU'
    (bU'.trans (le_max_right _ _)) meat
  have lA := (ha (Q,J) ⟨hQ',hJ⟩).2.2
  exact standardizedScoreMoment μ _ B y x lA bβ hη hδ my mx iy ix moment

end
end GenericML.GaussianOLS
