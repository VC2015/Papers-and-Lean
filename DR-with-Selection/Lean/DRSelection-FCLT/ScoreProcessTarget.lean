import VectorGramLaw
import ScoreIncrements
import GridCovarianceConsistency
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.ScoreIncrements DRSelection.Inference DRSelection.GaussianDyadic DRSelection.CountableGaussian
open scoped Topology RealInnerProductSpace
noncomputable section
namespace DRSelection.ScoreLimit
variable {Z W Θ : Type*} [MeasurableSpace Z] [MeasurableSpace W] [PseudoMetricSpace Θ]
private noncomputable def scoreProcessTargetLocalInstance0 : MeasurableSpace C(Interval,ℝ) := borel _
attribute [local instance] scoreProcessTargetLocalInstance0

/-- A finite vector of three-cell scores, evaluated along its true parameter
curve, has a single continuous Gaussian target with the population cross-
covariances. A selected strip bound suffices for the outcome coordinate. -/
theorem score_target {d : ℕ} (P : Measure (Z × W)) [IsProbabilityMeasure P]
    {D : Set W} (hD : MeasurableSet D) {Y : W → ℝ} (hY : Measurable Y)
    (a : Fin d → Fin 3 → Θ → Z → ℝ) (ha : ∀ c i ξ, Measurable (a c i ξ))
    (ξ : ℝ → Θ) (A B C M : ℝ)
    (bound : ∀ c i y z, |a c i (ξ y) z| ≤ B)
    (lip : ∀ c i s t z, |a c i (ξ s) z - a c i (ξ t) z| ≤ C * dist (ξ s) (ξ t))
    (jump : ∀ c t z, |a c 0 (ξ t) z - a c 1 (ξ t) z| ≤ C)
    (curve : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dist (ξ s) (ξ t) ≤ A * |s-t|)
    (strip : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, P.real (Prod.snd ⁻¹' band D Y s t) ≤ M*|s-t|)
    (mean : ∀ c (t : Interval), (∫ x, score D Y (a c) t (ξ t) x ∂P) = 0) :
    ∃ F : (ℕ → ℝ) → Fin d → C(Interval,ℝ), AEMeasurable F draws ∧
      IsTightMeasureSet {draws.map F} ∧
      ∀ (k : ℕ) (c : Fin k → Fin d) (t : Fin k → Interval),
        ∃ V : GridPSD k, draws.map (fun w j => F w (c j) (t j)) = gridGaussianLaw V.property.sqrt ∧
          V.val = GridConsistency.popCov P (fun j x => score D Y (a (c j)) (t j) (ξ (t j)) x) := by
  let S := fun c t => score D Y (a c) t (ξ t)
  have mem (c : Fin d) (t : ℝ) : MemLp (S c t) 2 P := by
    apply MemLp.of_bound (measurable_score hD hY (ha c) t (ξ t)).aestronglyMeasurable B
    apply ae_of_all
    intro x
    change |score D Y (a c) t (ξ t) x| ≤ B
    unfold score
    split_ifs <;> apply bound
  let f := fun c t => (mem c t).toLp (S c t)
  have rate (c : Fin d) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖f c s - f c t‖^2 ≤ (2*(A^2 + M)*C^2)*|s-t| := by
    have hi := (score_increment_constant P hD hY (ha c) s t (ξ s) (ξ t) C
      (fun i => lip c i s t) (jump c t) (strip s hs t ht)).2
    have hn : ‖f c s - f c t‖^2 = ∫ x, (S c s x - S c t x)^2 ∂P := by
      rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (f c s) (f c t),(mem c s).coeFn_toLp,(mem c t).coeFn_toLp] with x hsub h1 h2
      rw [hsub]
      change ((f c s) x - (f c t) x) * ((f c s) x - (f c t) x) = _
      rw [show (f c s) x = S c s x from h1,show (f c t) x = S c t x from h2,pow_two]
    rw [hn]
    apply hi.trans
    have hunit : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
    have h := pow_le_pow_left₀ dist_nonneg (curve s hs t ht) 2
    have hr := mul_le_mul_of_nonneg_right hunit (abs_nonneg (s-t))
    rw [mul_pow] at h
    have h' : dist (ξ s) (ξ t)^2 ≤ A^2*|s-t| :=
      h.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hr] : |s-t|^2 ≤ |s-t|) (sq_nonneg _))
    calc _ ≤ 2*(A^2*|s-t|+M*|s-t|)*C^2 := by gcongr
         _ = _ := by ring
  obtain ⟨F,hF,_,hT,hg⟩ := vector_interval_gram_law f (fun _ => 2*(A^2+M)*C^2) rate
  refine ⟨F,hF,hT,?_⟩
  intro k c t
  refine ⟨featureGram (fun j => f (c j) (t j)),hg k c t,?_⟩
  funext j l
  change inner (f (c j) (t j)) (f (c l) (t l)) = _
  rw [GridConsistency.popCov,mean,zero_mul,sub_zero,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(mem (c j) (t j)).coeFn_toLp,(mem (c l) (t l)).coeFn_toLp] with x h1 h2
  change (f (c l) (t l)) x * (f (c j) (t j)) x = _
  rw [show (f (c j) (t j)) x = S (c j) (t j) x from h1,
    show (f (c l) (t l)) x = S (c l) (t l) x from h2,mul_comm]

end DRSelection.ScoreLimit
