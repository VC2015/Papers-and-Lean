import ExtremalQR.RegressionGaussian
import ExtremalQR.JointRegressionScores

/-! The joint score at fixed positive multiples of the intermediate level has
the covariance factor in (5.8). All coordinates use the same observations. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.KernelScores

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P μ κ Q q K ξ mode)

def atLevel (l : ℝ) (hl : 0 < l) (mq : ∀ n, Measurable (fun x => q x (S.p n*l))) :
    IntermediateSample P μ κ Q q K ξ mode where
  T := S.T
  p n := S.p n*l
  Z := S.Z
  measurable := S.measurable
  indep := S.indep.atLevel (tendsto_nhdsWithin_iff.mp S.small).2 l hl
  law := S.law
  small := tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp S.small).1.mul_const l,
    (tendsto_nhdsWithin_iff.mp S.small).2.mono fun _ hp => mul_pos hp hl⟩
  count := by simpa [mul_right_comm] using S.count.atTop_mul_const hl
  densities := S.densities
  cuts := S.cuts
  compactK := S.compactK
  measurable_q := mq

omit [IsProbabilityMeasure P] in
/-- All responses in a row avoid their conditional quantile almost surely,
eventually along an intermediate sequence. -/
theorem eventually_no_ties :
    ∀ᶠ n in atTop, ∀ᵐ w ∂P, ∀ i, (S.Z n i w).2 ≠ q (S.Z n i w).1 (S.p n) := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  filter_upwards [S.small.eventually (S.densities.calibration (fun x => κ x) S.cuts hlo hK)] with n hn
  let E := {z : X × ℝ | z.2 = q z.1 (S.p n)}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd ((S.measurable_q _).comp measurable_fst)
  have null : (μ ⊗ₘ κ) E = 0 := by
    rw [Measure.compProd_apply hE]
    have he (x : X) : (Prod.mk x ⁻¹' E) = {q x (S.p n)} := rfl
    simp_rw [he,fun x => (hn x).2.2]
    simp
  apply ae_all_iff.mpr
  intro i
  apply ae_iff.mpr
  simpa only [not_not] using (show P (S.Z n i ⁻¹' E) = 0 by
    rw [← Measure.map_apply (S.measurable _ _) hE,S.law,null])

/-- Stack any list of level-coordinate pairs. Dividing each score by its own
root count gives the factor min(lᵢ,lⱼ)/sqrt(lᵢlⱼ) in the Gaussian law. -/
theorem stacked_scores {d k : ℕ} (row : X → Fin d → ℝ)
    (meas : ∀ j, Measurable (fun x => row x j)) (B : Fin d → NNReal)
    (bound : ∀ j x, |row x j| ≤ B j) (a : Fin k → Fin d)
    (l : Fin k → ℝ) (hl : ∀ i, 0 < l i) (mq : ∀ i n, Measurable (fun x => q x (S.p n*l i))) :
    let L := fun i => S.atLevel (l i) (hl i) (mq i)
    let U := fun n w i => (L i).scoreVector row n w (a i)
    let D := fun i j => (∫ x, row x (a i)*row x (a j) ∂μ)*min (l i) (l j)/Real.sqrt (l i*l j)
    ∃ G : ProbabilityMeasure (Fin k → ℝ),
      (∀ t : Fin k → ℝ, (∫ v : Fin k → ℝ, Complex.exp ((↑(∑ i, v i*t i):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      ∃ mU : ∀ n, Measurable (U n), Tendsto (fun n =>
        ProbabilityMeasure.map (⟨P,inferInstance⟩ : ProbabilityMeasure Ω) (mU n).aemeasurable) atTop (𝓝 G) := by
  intro L U D
  let c := fun i => (Real.sqrt (l i))⁻¹
  let b := fun i x => c i*row x (a i)
  have hc i : 0 ≤ c i := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let C : Fin k → NNReal := fun i => ⟨c i*(B (a i):ℝ),mul_nonneg (hc i) (B (a i)).coe_nonneg⟩
  have mb i : Measurable (b i) := (meas (a i)).const_mul _
  have hb i x : |b i x| ≤ C i := by
    rw [show |b i x| = c i*|row x (a i)| by simp [b,abs_mul,abs_of_nonneg (hc i)]]
    exact mul_le_mul_of_nonneg_left (bound _ _) (hc i)
  obtain ⟨G,hG,hweak⟩ := S.joint_scores_from_densities b l hl C mb hb (fun n i => mq i n)
  have he (i j) : (∫ x, b i x*b j x ∂μ)*min (l i) (l j) = D i j := by
    have eq (x) : b i x*b j x = (c i*c j)*(row x (a i)*row x (a j)) := by dsimp [b]; ring
    simp_rw [eq,integral_const_mul]
    simp only [D,c,Real.sqrt_mul (hl i).le,div_eq_mul_inv,mul_inv_rev]
    ring
  have mU n : Measurable (U n) := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (a i)).comp ((L i).measurable_scoreVector row meas n)
  refine ⟨G,by simpa only [he] using hG,mU,hweak.congr' ?_⟩
  have hn := eventually_all.mpr (fun i => (L i).eventually_no_ties)
  filter_upwards [hn] with n hn
  apply Subtype.ext
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr hn] with w hw
  ext i
  change (∑ j, weightedHit (b i) _ _ (S.Z n j w))/S.rootCount n =
    (∑ j, row (S.Z n j w).1 (a i)*((if (S.Z n j w).2 ≤ q (S.Z n j w).1 (S.p n*l i) then 1 else 0)-S.p n*l i))/(L i).rootCount n
  have eq (j : Fin (S.T n)) : weightedHit (b i) (fun x => q x (S.p n*l i)) (S.p n*l i) (S.Z n j w) =
      c i*(row (S.Z n j w).1 (a i)*((if (S.Z n j w).2 ≤ q (S.Z n j w).1 (S.p n*l i) then 1 else 0)-S.p n*l i)) := by
    have h : (S.Z n j w).2 ≠ q (S.Z n j w).1 (S.p n*l i) := hw i j
    simp [weightedHit,ExtremalQR.Intermediate.eventHit,Set.indicator,b,le_iff_lt_or_eq,h,mul_assoc]
  simp_rw [eq]
  rw [← Finset.mul_sum]
  have root : (L i).rootCount n = Real.sqrt (l i)*S.rootCount n := by
    change Real.sqrt (S.p n*l i*↑(S.T n)) = Real.sqrt (l i)*Real.sqrt (S.p n*↑(S.T n))
    rw [← Real.sqrt_mul (hl i).le]
    ring_nf
  rw [root]
  dsimp only [c]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end ExtremalQR.Curvature.IntermediateSample
