import ExtremalQR.RegressionGaussian
import ExtremalQR.WeakTightness

/-! Under either sampling clause the normalized coefficient estimator is
asymptotically equivalent to the inverse Hessian applied to the score. Its limiting
law is the image of the centered design Gaussian by this linear transformation. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Intermediate ExtremalQR.StochasticArgmin

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
variable {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ

/-- The single-level regression limit (5.4). The map `H` represents the
population Hessian `Q_H`: its diagonal is the weighted second-moment integral.
Symmetry and coercivity express full rank on the coefficient space. The result
uses every measurable selection of the empirical check-loss minimizer. -/
theorem iid_regression_weak (row : X → V d) (meas : ∀ j, Measurable (fun x => row x j))
    (B : Fin d → NNReal) (bound : ∀ j x, |row x j| ≤ B j)
    (β : ℕ → V d) (hβ : ∀ n x, q x (S.p n) = designFunctional (row x) (β n))
    (fit : ℕ → Ω → V d) (mfit : ∀ n, Measurable (fit n))
    (minim : ∀ n w t, ∑ i, Extreme.checkLoss (S.p n)
        ((S.Z n i w).2 - designFunctional (row (S.Z n i w).1) (fit n w)) ≤
      ∑ i, Extreme.checkLoss (S.p n) ((S.Z n i w).2 - designFunctional (row (S.Z n i w).1) t))
    {m : ℝ} (hm : 1 < m) (H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ))
    (symm : ∀ u v, H u v = H v u)
    (coercive : ∃ h > 0, ∀ z : V d, h*‖z‖^2 ≤ H z z)
    (moment : ∀ z, H z z = ∫ x, (designFunctional (row x) z)^2/(K x)^ξ ∂μ) :
    let c := curvature m ξ
    let z := fun n w => S.scale m n • (fit n w-β n)
    ∃ G : ProbabilityMeasure (V d),
      (∀ t : V d, (∫ v : V d, Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*(∫ x, row x i*row x j ∂μ)):ℂ)/2)) ∧
      ∃ mz : ∀ n, Measurable (z n),
        (∀ r > 0, Tendsto (fun n => P.toMeasure {w | r ≤ dist (z n w) (inverseScore H c (S.scoreVector row n w))}) atTop (𝓝 0)) ∧
        Tendsto (fun n => P.map (mz n).aemeasurable) atTop
        (𝓝 (G.map (inverseScore H c).continuous_of_finiteDimensional.measurable.aemeasurable)) := by
  intro c z
  let ell := fun x => designFunctional (row x)
  let W := S.score ell
  let b := fun n w => inverseScore H c (S.scoreVector row n w)
  let g := fun n w t => S.drift m (fun x => ell x t) n w
  let F := fun n w t => W n w t+g n w t
  let A := fun n w t => objective H (W n w) c t
  have hc : 0 < c := curvature_pos hm ξ
  have mZ (n) : Measurable (z n) := by
    exact ((mfit n).sub (measurable_const (a := β n))).const_smul (S.scale m n)
  have mb (n) : Measurable (b n) :=
    (inverseScore H c).continuous_of_finiteDimensional.measurable.comp (S.measurable_scoreVector row meas n)
  obtain ⟨G,hG,hW⟩ := S.score_gaussian row meas B bound
  let ν := G.map (inverseScore H c).continuous_of_finiteDimensional.measurable.aemeasurable
  have hb : Tendsto (fun n => P.map (mb n).aemeasurable) atTop (𝓝 ν) := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ G hW
      (inverseScore H c).continuous_of_finiteDimensional
    apply hh.congr
    intro n
    apply Subtype.ext
    exact Measure.map_map (inverseScore H c).continuous_of_finiteDimensional.measurable
      (S.measurable_scoreVector row meas n)
  have close : ∀ r > 0, Tendsto (fun n => P.toMeasure {w | r ≤ dist (z n w) (b n w)}) atTop (𝓝 0) := by
    have eqb (n w) : b n w = solution H (W n w) c := by
      change solution H (designFunctional _) c = solution H (S.score _ n w) c
      rw [S.score_is_designFunctional]
    have ct : Continuous (fun z : V d => c/2 * H z z) := by
      let H' := LinearMap.toContinuousLinearMap.toLinearMap.comp H.toLinearMap
      let h := (LinearMap.toContinuousLinearMap H').continuous₂
      exact continuous_const.mul (h.comp (continuous_id.prodMk continuous_id))
    have hqform (t : V d) : c/2*H t t = ∫ x, (ell x t)^2/2*(curvature m ξ/(K x)^ξ) ∂μ := by
      rw [moment,← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by dsimp [ell,c]; ring
    have lelm (t) : Measurable (fun x => ell x t) := by
      simp only [ell,designFunctional_apply]
      exact Finset.measurable_sum _ fun j _ => (meas j).mul_const _
    have lelb (t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |ell x t| ≤ C := by
      refine ⟨∑ j, (B j:ℝ)*|t j|,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
      intro x
      simp only [ell, designFunctional_apply]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bound j x) (abs_nonneg _)
    have approx := S.uniform_quadratic_drift ell lelm lelb hm _ ct hqform
    obtain ⟨a,ha,hco⟩ := coercive
    have gap (n w t) : c/2*a*‖t-b n w‖^2 ≤ A n w t-A n w (b n w) := by
      have eq := objective_gap H (W n w) hc.ne' symm (t-b n w)
      rw [← eqb,add_sub_cancel] at eq
      rw [show A n w t-A n w (b n w) = _ from eq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hco _) (by positivity)
    have cv (n w) : ConvexOn ℝ univ (F n w) := (W n w).convexOn (s := univ) convex_univ |>.add (S.convex_drift ell m n w)
    have tight := tight_of_weak P b mb ν hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (S.scale_eventually_pos hm)
    let j := fun n : ℕ => n+N
    have hj : Tendsto j atTop atTop := tendsto_add_atTop_nat _
    have Hmin n w := S.normalized_minimizes ell (β (j n)) (fit (j n) w) (j n) w
      (hβ _) (hN (j n) (Nat.le_add_left _ _)) (minim (j n) w)
    intro r hr
    apply (tendsto_add_atTop_iff_nat N).mp
    apply close_optimizers P.toMeasure (fun n => F (j n)) (fun n => A (j n)) (fun n => z (j n))
      (fun n => b (j n)) (c := c/2*a) (by positivity) (fun n => gap (j n)) (fun n => cv (j n))
      Hmin _ _ r hr
    · intro η hη
      obtain ⟨M,hM,hp⟩ := tight η hη
      exact ⟨M,hM,hj.eventually hp⟩
    · intro R hR δ hδ
      apply ((approx R hR δ hδ).comp hj).congr
      intro n
      apply congrArg P.toMeasure
      ext w
      simp only [F,A,objective,add_sub_add_left_eq_sub,g,Function.comp_apply]
  exact ⟨G,hG,mZ,close,weak_of_close P z b mZ mb ν hb close⟩

end ExtremalQR.Curvature.IntermediateSample
