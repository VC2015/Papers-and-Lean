import ProbabilityApproximation.Bentkus.Induction
import ProbabilityApproximation.ConvexGeometry.GaussianShellCoarea

/-! A finite-error convex-set Gaussian approximation for a perturbed sum of
independent standardized scores. We apply both the Bentkus normal approximation
and Ball's Gaussian boundary estimate from the pinned upstream formalization. -/
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal
namespace GenericML.GaussianOLS
noncomputable section
universe u

local instance convexSpaceConvexApproximation {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

/-- With high probability the statistic T is close to the normalized score
sum. The resulting bound is simultaneous over all measurable convex sets.
No independence between T and the sum is needed. -/
theorem perturbConvexGaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W T : Ω → EuclideanSpace ℝ (Fin d))
    (eta : ℝ) (bound' : ∀ (B : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet B →
      Convexity.IsConvexSet ℝ B →
      |μ.real (W ⁻¹' B) - (stdGaussian (EuclideanSpace ℝ (Fin d))).real B| ≤ eta)
    (r : ℝ) (hr : 0 < r) (A : Set (EuclideanSpace ℝ (Fin d)))
    (hm : MeasurableSet A) (hc : Convexity.IsConvexSet ℝ A) :
    |μ.real (T ⁻¹' A) - (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
      eta + ballGaussianPerimeterConstant d*r + μ.real {ω | r ≤ dist (W ω) (T ω)} := by
  let G := stdGaussian (EuclideanSpace ℝ (Fin d))
  let O := Metric.cthickening r (closure A)
  let I := convexInnerParallel A r
  let bad := {ω | r ≤ dist (W ω) (T ω)}
  have hI : MeasurableSet I := measurableSet_convexInnerParallel _ _
  have hO : MeasurableSet O := Metric.isClosed_cthickening.measurableSet
  have bu := bound' O hO (cthickening_isConvexSet (closure_isConvexSet hc) hr.le)
  have bl := bound' I hI (convexInnerParallel_isConvexSet hc r)
  have shell := stdGaussian_shell_pair_le_ball hc hr.le
  have incA : A ⊆ O := subset_closure.trans (Metric.self_subset_cthickening _)
  have incI : I ⊆ A := convexInnerParallel_subset A hr
  have su : G.real O-G.real A ≤ ballGaussianPerimeterConstant d*r := by
    rw [← measureReal_sdiff incA hm]; exact shell.1
  have sl : G.real A-G.real I ≤ ballGaussianPerimeterConstant d*r := by
    rw [← measureReal_sdiff incI hI]; exact shell.2
  have upper : T ⁻¹' A ⊆ W ⁻¹' O ∪ bad := by
    intro ω h
    by_cases hbad : r ≤ dist (W ω) (T ω)
    · exact Or.inr hbad
    · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ r _ (subset_closure h) (le_of_not_ge hbad))
  have lower : W ⁻¹' I ⊆ T ⁻¹' A ∪ bad := by
    intro ω h
    by_cases hbad : r ≤ dist (W ω) (T ω)
    · exact Or.inr hbad
    · left
      apply (mem_convexInnerParallel_iff_ball_subset.mp h)
      simpa only [Metric.mem_ball,dist_comm] using lt_of_not_ge hbad
  have hu := (measureReal_mono (μ := μ) upper).trans (measureReal_union_le _ _)
  have hl := (measureReal_mono (μ := μ) lower).trans (measureReal_union_le _ _)
  change |μ.real (T ⁻¹' A)-G.real A| ≤ eta+ballGaussianPerimeterConstant d*r+μ.real bad
  exact abs_le.mpr ⟨by linarith [(abs_le.mp bl).1],by linarith [(abs_le.mp bu).2]⟩


theorem studentizedConvexApproximation :
    ∃ C : ℝ, 0 < C ∧ ∀ {d n : ℕ} (_ : 0 < d)
      {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ i, MemLp (X i) 3 μ) (_ : iIndepFun X μ)
      (_ : ∀ i, ∫ ω, X i ω ∂μ = 0)
      (_ : ∀ x y, covarianceBilin (μ.map (fun ω ↦ ∑ i, X i ω)) x y = inner ℝ x y)
      (T : Ω → EuclideanSpace ℝ (Fin d)) (r : ℝ) (_ : 0 < r)
      (A : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet A)
      (_ : Convexity.IsConvexSet ℝ A),
      |μ.real (T ⁻¹' A) - (stdGaussian (EuclideanSpace ℝ (Fin d))).real A| ≤
        C * (d : ℝ) ^ (1/4:ℝ) * (∑ i, ∫ ω, ‖X i ω‖ ^ 3 ∂μ)
          + ballGaussianPerimeterConstant d * r +
          μ.real {ω | r ≤ dist (∑ i, X i ω) (T ω)} := by
  obtain ⟨C,hC,bound⟩ := exists_bentkus_identity_covariance_constant.{u}
  refine ⟨C,hC,?_⟩
  intro d n hd Ω _ μ _ X h3 hi h0 cov T r hr A hm hc
  let W := fun ω => ∑ i, X i ω
  apply perturbConvexGaussian μ W T _ _ r hr A hm hc
  intro B hB cB
  have h := bound hd μ X h3 hi h0 cov B hB cB
  have hW : AEMeasurable W μ := (memLp_finsetSum Finset.univ (fun i _ => h3 i)).aemeasurable
  simpa only [Measure.map_apply_of_aemeasurable hW hB, Measure.real, W] using h

end
end GenericML.GaussianOLS
