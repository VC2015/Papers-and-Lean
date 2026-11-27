import HilbertTarget
import ContinuousGridLaws

/-! The increment condition on the score features controls both parts of
the construction. It yields a continuous sample path for the Gaussian
grid process and makes its covariance continuous as the grid points
approach the desired thresholds. -/

open MeasureTheory ProbabilityTheory Set Matrix
open DRSelection.Inference DRSelection.CountableGaussian
open scoped Topology RealInnerProductSpace

noncomputable section
namespace DRSelection.GaussianDyadic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- A linear bound on squared Hilbert increments gives uniform continuity
of the score feature map on the threshold interval. -/
theorem feature_uniform_continuous (f : ℝ → H) (C : ℝ)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f s-f t‖^2 ≤ C*|s-t|) :
    UniformContinuous (fun t : Interval => f t) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have B : 0 < |C|+1 := by positivity
  refine ⟨ε^2/(|C|+1),div_pos (sq_pos_of_pos hε) B,fun {s t} hst => ?_⟩
  change |(s:ℝ)-(t:ℝ)| < ε^2/(|C|+1) at hst
  have h := (lt_div_iff₀ B).mp hst
  have h' := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (show |C| ≤ |C|+1 by linarith))
    (abs_nonneg ((s:ℝ)-(t:ℝ)))
  rw [dist_eq_norm]
  nlinarith [hr _ s.property _ t.property,norm_nonneg (f s-f t)]

/-- A loading matrix with the feature Gram covariance gives the canonical
joint Gaussian law, irrespective of its column count. -/
theorem gaussian_law_of_feature_cov {k N : ℕ} (A : Fin k → Fin N → ℝ) (v : Fin k → H)
    (cov : ∀ j l, gridCov A j l = inner (v j) (v l)) :
    gridGaussianLaw A = gridGaussianLaw (featureGram v).property.sqrt := by
  let V := featureGram v
  apply gridGaussianLaw_eq_of_cov
  have hG : gridCov V.property.sqrt = V.val := by
    have hh : gridCov V.property.sqrt = V.property.sqrt * V.property.sqrtᴴ := by
      ext j l
      simp [gridCov,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rw [hh,V.property.posSemidef_sqrt.isHermitian,V.property.sqrt_mul_self]
  rw [show gridCov (featureGram v).property.sqrt = V.val from hG]
  exact funext fun j => funext fun l => cov j l

private noncomputable def intervalGramLawLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] intervalGramLawLocalInstance0
private noncomputable def intervalGramLawLocalInstance1 : BorelSpace C(Interval,ℝ) := ⟨rfl⟩
attribute [local instance] intervalGramLawLocalInstance1

/-- A score curve satisfying the squared-increment bound has a centered
Gaussian target with continuous paths. Its finite-dimensional laws at arbitrary
thresholds have the actual Gram covariance of the score vectors. -/
theorem interval_gram_law (f : ℝ → H) (C : ℝ)
    (hr : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖f s-f t‖^2 ≤ C*|s-t|) :
    ∃ F : (ℕ → ℝ) → C(Interval,ℝ), AEMeasurable F draws ∧
      IsProbabilityMeasure (draws.map F) ∧ IsTightMeasureSet {draws.map F} ∧
      ∀ (k : ℕ) (t : Fin k → Interval), draws.map (fun w j => F w (t j)) =
        gridGaussianLaw (featureGram (fun j => f (t j))).property.sqrt := by
  obtain ⟨F,hF,hP,hT,hgrid⟩ := continuous_gram_target f C hr
  refine ⟨F,hF,hP,hT,fun k => off_grid_gaussian_law draws F hF (fun t : Interval => f t)
    (feature_uniform_continuous f C hr).continuous ?_⟩
  intro m a
  let s (j : Fin k) := gridNode m (a j).val (Nat.le_of_lt_succ (a j).isLt)
  obtain ⟨N,A,hlaw,hcov⟩ := hgrid k (fun _ => m) (fun j => (a j).val) (fun j => Nat.le_of_lt_succ (a j).isLt)
  exact hlaw.trans (gaussian_law_of_feature_cov A (fun j => f (s j)) hcov)

end DRSelection.GaussianDyadic
