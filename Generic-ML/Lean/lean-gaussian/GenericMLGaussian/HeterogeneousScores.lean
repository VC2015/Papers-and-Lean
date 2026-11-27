import GenericMLGaussian.ConvexApproximation
import GenericMLGaussian.GaussianOLSLLN

/-! Lemma J.1, on a fixed regular conditional law. The standardized score
summands may have different laws. The constants are uniform over convex sets. -/
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace GenericML.HeterogeneousScores
noncomputable section
universe u

local instance {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

/-- Passing from a row-average third moment of whitened scores to the
sum of the third moments of the normalized scores costs 1/√g. -/
theorem normalizedThirdMoment {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] (P : Measure Ω) {g : ℕ} (hg : 0 < g)
    (U : Fin g → Ω → E) {B : ℝ}
    (mom : (∑ i, ∫ ω, ‖U i ω‖^3 ∂P)/(g:ℝ) ≤ B) :
    (∑ i, ∫ ω, ‖(Real.sqrt (g:ℝ))⁻¹ • U i ω‖^3 ∂P) ≤ B/Real.sqrt g := by
  have hp : 0 < (g:ℝ) := by exact_mod_cast hg
  have hs := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),mul_pow,integral_const_mul]
  rw [← mul_sum]
  apply (le_div_iff₀ hs).mpr
  have hm := (div_le_iff₀ hp).mp mom
  field_simp [hs.ne']
  simpa only [hs2, mul_comm] using hm

/-- Finite fixed-dimension convex-set approximation for heterogeneous
centered score blocks with identity covariance after whitening. -/
theorem blockScoreGaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ {d g : ℕ} (_ : 0 < d) (_ : 0 < g)
      {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : Fin g → Ω → EuclideanSpace ℝ (Fin d)) (B : ℝ)
      (X : Fin g → Ω → EuclideanSpace ℝ (Fin d))
      (_ : ∀ i ω, X i ω = (Real.sqrt (g:ℝ))⁻¹ • U i ω)
      (_ : (∑ i, ∫ ω, ‖U i ω‖^3 ∂P)/(g:ℝ) ≤ B)
      (_ : ∀ i, MemLp (X i) 3 P) (_ : iIndepFun X P)
      (_ : ∀ i, ∫ ω, X i ω ∂P = 0)
      (_ : ∀ x y, covarianceBilin (P.map (fun ω => ∑ i, X i ω)) x y = inner ℝ x y)
      (A : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet A) (_ : Convexity.IsConvexSet ℝ A),
      |P.real {ω | (∑ i, X i ω) ∈ A} - (stdGaussian _).real A| ≤
        C * (d:ℝ)^(1/4:ℝ) * (B/Real.sqrt g) := by
  obtain ⟨C,hC,h⟩ := exists_bentkus_identity_covariance_constant.{u}
  refine ⟨C,hC,?_⟩
  intro d g hd hg Ω _ P _ U B X scaled bound h3 indep zero cov A hA convex
  have base := h hd P X h3 indep zero cov A hA convex
  have meas : AEMeasurable (fun ω => ∑ i, X i ω) P :=
    (memLp_finsetSum univ (fun i _ => h3 i)).aemeasurable
  simp only [Measure.map_apply_of_aemeasurable meas hA] at base
  have scaledBound : (∑ i, ∫ ω, ‖X i ω‖^3 ∂P) ≤ B/Real.sqrt g := by
    simp_rw [scaled]
    exact normalizedThirdMoment P hg U bound
  exact base.trans (mul_le_mul_of_nonneg_left scaledBound (by positivity))

/-- A conditional row can be analyzed on its own probability space. If the
feasible statistic is close to the normalized score sum, the approximation
is uniform over all convex test sets. The dimension stays fixed and the
number of blocks may grow at any rate. -/
theorem heterogeneousFitLimit {d : ℕ} (hd : 0 < d) {Ω : ℕ → Type u}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (g : ℕ → ℕ) (grow : Tendsto g atTop atTop)
    (U X : ∀ n, Fin (g n) → Ω n → EuclideanSpace ℝ (Fin d))
    (scaled : ∀ n i ω, X n i ω = (Real.sqrt (g n:ℝ))⁻¹ • U n i ω)
    (B : ℝ) (mom : ∀ n, (∑ i, ∫ ω, ‖U n i ω‖^3 ∂P n)/(g n:ℝ) ≤ B)
    (h3 : ∀ n i, MemLp (X n i) 3 (P n)) (indep : ∀ n, iIndepFun (X n) (P n))
    (zero : ∀ n i, ∫ ω, X n i ω ∂P n = 0)
    (cov : ∀ n x y, covarianceBilin ((P n).map (fun ω => ∑ i, X n i ω)) x y = inner ℝ x y)
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin d))
    (close : ∀ r > 0, ∀ p > 0, ∀ᶠ n in atTop,
      (P n).real {ω | r ≤ dist (∑ i, X n i ω) (T n ω)} ≤ p) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Convexity.IsConvexSet ℝ A → |(P n).real (T n ⁻¹' A)-(stdGaussian _).real A| ≤ ε := by
  obtain ⟨C,hC,h⟩ := blockScoreGaussian.{u}
  intro ε he
  have hs : Tendsto (fun n => Real.sqrt (g n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have decay : Tendsto (fun n => C*(d:ℝ)^(1/4:ℝ)*(B/Real.sqrt (g n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop hs : Tendsto (fun n => B/Real.sqrt (g n:ℝ)) atTop (𝓝 0)).const_mul (C*(d:ℝ)^(1/4:ℝ))
  let K := ballGaussianPerimeterConstant d
  let r := (ε/3)/(|K|+1)
  have hq : 0 < ε/3 := by linarith
  have hr : 0 < r := div_pos hq (by positivity)
  have hk : K*r ≤ ε/3 := by
    have mul : r*(|K|+1) = ε/3 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hr.le]
  filter_upwards [grow.eventually (eventually_gt_atTop 0), decay.eventually_lt_const hq,
    close r hr (ε/3) hq] with n hn herr hbad
  intro A hA hconv
  have sc := h hd hn (P n) (U n) B (X n) (scaled n) (mom n) (h3 n) (indep n) (zero n) (cov n)
  have z := GenericML.GaussianOLS.perturbConvexGaussian (P n) (fun ω => ∑ i, X n i ω) (T n)
    _ sc r hr A hA hconv
  change ballGaussianPerimeterConstant d * r ≤ ε/3 at hk
  linarith


end
end GenericML.HeterogeneousScores
