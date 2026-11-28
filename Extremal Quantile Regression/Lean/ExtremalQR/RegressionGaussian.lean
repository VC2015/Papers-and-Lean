import ExtremalQR.JointRegressionScores
import ExtremalQR.QuantileCalibration
import ExtremalQR.RegressionRepresentation

/-! The score driving the regression criterion is the empirical average of
design-weighted quantile hits. We identify its joint Gaussian law and the
inverse-Hessian transformation that appears in (5.4). -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Intermediate ExtremalQR.KernelScores

private abbrev Coef (d : ℕ) := Fin d → ℝ
variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P μ κ Q q K ξ mode)
variable {d : ℕ}

noncomputable def designFunctional (r : Coef d) : Coef d →ₗ[ℝ] ℝ :=
  ∑ j, (r j) • LinearMap.proj j

@[simp] theorem designFunctional_apply (r t : Coef d) :
    designFunctional r t = ∑ j, r j*t j := by simp [designFunctional]

/-- The continuous inverse-Hessian transformation of a score vector in
coefficient coordinates. The negative sign follows the paper's score convention. -/
noncomputable def inverseScore (H : Coef d ≃ₗ[ℝ] (Coef d →ₗ[ℝ] ℝ)) (c : ℝ) :
    Coef d →ₗ[ℝ] Coef d where
  toFun v := solution H (designFunctional v) c
  map_add' v w := by
    unfold solution
    rw [show designFunctional (v+w) = designFunctional v + designFunctional w by
      ext z; simp [Finset.sum_add_distrib,add_mul],smul_add,map_add]
  map_smul' a v := by
    unfold solution
    rw [show designFunctional (a • v) = a • designFunctional v by
      ext z; simp [Finset.mul_sum,mul_assoc],smul_comm,map_smul]
    rfl

/-- The weak-indicator version of the sample score, in coordinates. -/
noncomputable def scoreVector (row : X → Coef d) (n : ℕ) (w : Ω) : Coef d :=
  fun j => (∑ i, row (S.Z n i w).1 j *
    ((if (S.Z n i w).2 ≤ q (S.Z n i w).1 (S.p n) then (1:ℝ) else 0) - S.p n))/S.rootCount n

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem measurable_scoreVector (row : X → Coef d) (meas : ∀ j, Measurable (fun x => row x j))
    (n : ℕ) : Measurable (S.scoreVector row n) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have h₁ := measurable_fst.comp (S.measurable n i)
  have h₂ := measurable_snd.comp (S.measurable n i)
  exact ((meas j).comp h₁).mul ((Measurable.ite (measurableSet_le h₂ ((S.measurable_q n).comp h₁))
    measurable_const measurable_const).sub_const _)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem score_is_designFunctional (row : X → Coef d) (n : ℕ) (w : Ω) :
    S.score (fun x => designFunctional (row x)) n w = designFunctional (S.scoreVector row n w) := by
  apply LinearMap.ext
  intro t
  simp only [score,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,designFunctional_apply,
    scoreVector,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Weak convergence of the exact score in the sample loss identity. The
conditional quantile derivative excludes a tie at all sufficiently low levels. -/
theorem score_gaussian (row : X → Coef d) (meas : ∀ j, Measurable (fun x => row x j))
    (B : Fin d → NNReal) (bounded : ∀ j x, |row x j| ≤ B j) :
    ∃ G : ProbabilityMeasure (Coef d),
      (∀ t : Coef d, (∫ v : Coef d, Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*(∫ x, row x i*row x j ∂μ)):ℂ)/2)) ∧
      Tendsto (fun n => ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω)
        (S.measurable_scoreVector row meas n).aemeasurable) atTop (𝓝 G) := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  have cal := S.small.eventually (S.densities.calibration (fun x => κ x) S.cuts hlo hK)
  obtain ⟨G,hG,hweak⟩ := S.joint_scores_from_densities (fun i x => row x i) (fun _ => 1)
    (fun _ => zero_lt_one) B meas bounded (fun n _ => by simpa only [mul_one] using S.measurable_q n)
  refine ⟨G,by simpa using hG,hweak.congr' ?_⟩
  filter_upwards [cal] with n hn
  let E := {z : X × ℝ | z.2 = q z.1 (S.p n)}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd ((S.measurable_q _).comp measurable_fst)
  have null : (μ ⊗ₘ κ) E = 0 := by
    rw [Measure.compProd_apply hE]
    have he (x : X) : (Prod.mk x ⁻¹' E) = {q x (S.p n)} := rfl
    simp_rw [he,fun x => (hn x).2.2]
    simp
  have notie : ∀ᵐ w ∂P, ∀ i : Fin (S.T n), (S.Z n i w).2 ≠ q (S.Z n i w).1 (S.p n) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_iff.mpr
    simpa only [not_not] using (show P (S.Z n i ⁻¹' E) = 0 by
      rw [← Measure.map_apply (S.measurable _ _) hE,S.law,null])
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [notie] with w hw
  ext i
  simp only [ExtremalQR.GridTight.normalized,scoreVector,rootCount,Function.comp_apply,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hh := hw k
  simp [weightedHit,eventHit,Set.indicator,le_iff_lt_or_eq,hh]

end ExtremalQR.Curvature.IntermediateSample
