import BracketULLN
import FiniteGridGaussianLimit
import CondBLTransfer
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Consistency of the covariance matrix of a centered Gaussian multiplier
process on a fixed finite grid. -/
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology ComplexOrder
noncomputable section
namespace DRSelection.Inference.GridConsistency

variable {k n : ℕ}

noncomputable def avg (a : Fin n → ℝ) := univ.expect a

theorem avg_eq (a : Fin n → ℝ) : avg a = (∑ i, a i) / n := by
  simp [avg,Finset.expect_eq_sum_div_card]

noncomputable def empCov (a : Fin k → Fin n → ℝ) (j l : Fin k) :=
  avg (fun i => a j i * a l i) - avg (a j) * avg (a l)

noncomputable def centeredFactor (a : Fin k → Fin n → ℝ) (j : Fin k) (i : Fin n) :=
  (a j i - avg (a j)) / Real.sqrt n

/-- The Gaussian factor for the root-n centered multiplier sum gives
exactly the empirical covariance, including with singular grid covariances. -/
theorem centeredFactor_cov (a : Fin k → Fin n → ℝ) : gridCov (centeredFactor a) = empCov a := by
  funext j l
  by_cases hn : n = 0
  · subst n
    simp [gridCov,empCov,avg_eq]
  have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hprod (i : Fin n) : centeredFactor a j i * centeredFactor a l i =
      ((a j i - avg (a j)) * (a l i - avg (a l))) / n := by
    rw [centeredFactor,centeredFactor,div_mul_div_comm,←sq, Real.sq_sqrt hpos.le]
  simp only [gridCov,hprod,←sum_div,←avg_eq,empCov]
  have he (i : Fin n) : (a j i - avg (a j)) * (a l i - avg (a l)) =
       (a j i*a l i - a j i*avg (a l)) - avg (a j)*a l i + avg (a j)*avg (a l) := by ring
  simp_rw [he]
  simp only [avg,expect_add_distrib,expect_sub_distrib,←expect_mul,←mul_expect]
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  rw [expect_const univ_nonempty]
  ring

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

noncomputable def observed (W : ℕ → Ω → S) (ψ : Fin k → S → ℝ) (n : ℕ) (ω : Ω) : Fin k → Fin n → ℝ :=
  fun j i => ψ j (W i.val ω)

noncomputable def popCov (P : Measure S) (ψ : Fin k → S → ℝ) (j l : Fin k) : ℝ :=
  (∫ w, ψ j w * ψ l w ∂P) - (∫ w, ψ j w ∂P) * ∫ w, ψ l w ∂P

private theorem avg_obs {μ : Measure Ω} {P : Measure S}
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (g : S → ℝ) (mg : Measurable g) (ig : Integrable g P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => avg (fun i : Fin n => g (W i.val ω))) atTop (𝓝 (∫ w, g w ∂P)) := by
  filter_upwards [DRSelection.FCLT.BracketULLN.endpoint_slln μ P W ind same law g mg ig] with ω hω
  simpa only [avg_eq,Fin.sum_univ_eq_sum_range (fun i => g (W i ω)),DRSelection.FCLT.BracketULLN.average] using hω

theorem oracle_moments_ae (μ : Measure Ω) (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (ψ : Fin k → S → ℝ) (hm : ∀ j, Measurable (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 P) :
    ∀ᵐ ω ∂μ, (∀ j, Tendsto (fun n => avg (observed W ψ n ω j)) atTop (𝓝 (∫ w, ψ j w ∂P))) ∧
      (∀ j l, Tendsto (fun n => avg (fun i => observed W ψ n ω j i * observed W ψ n ω l i)) atTop
        (𝓝 (∫ w, ψ j w * ψ l w ∂P))) := by
  apply Filter.Eventually.and
  · exact ae_all_iff.2 fun j => avg_obs W ind same law _ (hm j) ((h2 j).integrable (by norm_num))
  · exact ae_all_iff.2 fun j => ae_all_iff.2 fun l =>
      avg_obs W ind same law _ ((hm j).mul (hm l)) ((h2 j).integrable_mul (h2 l))

theorem oracle_covariance_ae (μ : Measure Ω) (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (ψ : Fin k → S → ℝ) (hm : ∀ j, Measurable (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => gridCov (centeredFactor (observed W ψ n ω))) atTop
      (𝓝 (popCov P ψ)) := by
  filter_upwards [oracle_moments_ae μ P W ind same law ψ hm h2] with ω hω
  simp only [centeredFactor_cov]
  exact tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun l =>
    (hω.2 j l).sub ((hω.1 j).mul (hω.1 l))

/-- The empirical squared distance between the fitted and oracle row vectors. -/
noncomputable def meanSqError (e a : Fin k → Fin n → ℝ) : ℝ :=
  ∑ j, avg (fun i => (e j i - a j i)^2)

private theorem cross_vanish {s : ℕ → ℕ} (u v : (r : ℕ) → Fin (s r) → ℝ) {b : ℝ}
    (hu : Tendsto (fun r => avg (fun i => (u r i)^2)) atTop (𝓝 0))
    (hv : Tendsto (fun r => avg (fun i => (v r i)^2)) atTop (𝓝 b)) :
    Tendsto (fun r => avg (fun i => u r i * v r i)) atTop (𝓝 0) := by
  have hs : Tendsto (fun r => (avg (fun i => u r i * v r i))^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun r => univ.expect_mul_sq_le_sq_mul_sq (u r) (v r))
      (by simpa only [zero_mul] using hu.mul hv)
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs

private theorem difference_cov_path {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (f a : (r : ℕ) → Fin k → Fin (s r) → ℝ) (μ : Fin k → ℝ) (M : Fin k → Fin k → ℝ)
    (h1 : ∀ j, Tendsto (fun r => avg (a r j)) atTop (𝓝 (μ j)))
    (hM : ∀ j l, Tendsto (fun r => avg (fun i => a r j i * a r l i)) atTop (𝓝 (M j l)))
    (herr : Tendsto (fun r => meanSqError (f r) (a r)) atTop (𝓝 0)) :
    Tendsto (fun r => empCov (f r)) atTop (𝓝 (fun j l => M j l - μ j * μ l)) := by
  let e (r : ℕ) (j : Fin k) (i : Fin (s r)) := f r j i - a r j i
  have nn (r : ℕ) (j : Fin k) : 0 ≤ avg (fun i => (e r j i)^2) := expect_nonneg (fun _ _ => sq_nonneg _)
  have hsq (j : Fin k) : Tendsto (fun r => avg (fun i => (e r j i)^2)) atTop (𝓝 0) :=
    squeeze_zero (fun r => nn r j) (fun r => single_le_sum (fun i _ => nn r i) (mem_univ j)) herr
  have hones : Tendsto (fun r => avg (fun _ : Fin (s r) => (1:ℝ)^2)) atTop (𝓝 1) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hs.eventually (eventually_ge_atTop 1)] with r hr
    haveI : Nonempty (Fin (s r)) := Fin.pos_iff_nonempty.mp hr
    simp [avg,expect_const univ_nonempty]
  have hf1 (j : Fin k) : Tendsto (fun r => avg (f r j)) atTop (𝓝 (μ j)) := by
    have he := cross_vanish (fun r => e r j) (fun _ _ => 1) (hsq j) hones
    simp only [mul_one] at he
    have h := he.add (h1 j)
    simp only [zero_add] at h
    convert h using 1
    funext r
    simp only [e,avg,expect_sub_distrib,sub_add_cancel]
  apply tendsto_pi_nhds.2
  intro j
  apply tendsto_pi_nhds.2
  intro l
  apply Tendsto.sub _ ((hf1 j).mul (hf1 l))
  have hdiag (j : Fin k) : Tendsto (fun r => avg (fun i => (a r j i)^2)) atTop (𝓝 (M j j)) := by
    simpa only [pow_two] using hM j j
  have h := (((hM j l).add (cross_vanish (fun r => e r j) (fun r => a r l) (hsq j) (hdiag l))).add
    (cross_vanish (fun r => e r l) (fun r => a r j) (hsq l) (hdiag j))).add
    (cross_vanish (fun r => e r j) (fun r => e r l) (hsq j) (hsq l))
  simp only [add_zero] at h
  convert h using 1
  funext r
  simp only [avg,←expect_add_distrib]
  apply expect_congr rfl
  intro i _
  dsimp [e]
  ring

/-- Empirical mean-square consistency of the estimated contributions is enough
for consistency of their centered covariance matrix. The fit may use the
entire sample and need not preserve independence across observations. -/
theorem fitted_covariance_in_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (ψ : Fin k → S → ℝ) (hm : ∀ j, Measurable (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 P)
    (f : (n : ℕ) → Ω → Fin k → Fin n → ℝ)
    (mf : ∀ n j i, Measurable (fun ω => f n ω j i))
    (fit : TendstoInMeasure μ (fun n ω => meanSqError (f n ω) (observed W ψ n ω)) atTop 0) :
    TendstoInMeasure μ (fun n ω => gridCov (centeredFactor (f n ω))) atTop
      (fun _ => popCov P ψ) := by
  simp only [centeredFactor_cov]
  have meas (n : ℕ) : Measurable (fun ω => empCov (f n ω)) := by
    apply measurable_pi_lambda
    intro j
    apply measurable_pi_lambda
    intro l
    simp only [empCov,avg_eq]
    fun_prop (disch := solve_by_elim)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (meas n).aestronglyMeasurable)).2
  intro ns hns
  obtain ⟨rs,hrs,he⟩ := (fit.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨rs,hrs,?_⟩
  filter_upwards [he,oracle_moments_ae μ P W ind same law ψ hm h2] with ω he hω
  let σ := ns ∘ rs
  have hσ := (hns.comp hrs).tendsto_atTop
  exact difference_cov_path (s := σ) hσ (fun n => f (σ n) ω) (fun n => observed W ψ (σ n) ω)
    (fun j => ∫ w, ψ j w ∂P) (fun j l => ∫ w, ψ j w * ψ l w ∂P)
    (fun j => (hω.1 j).comp hσ) (fun j l => (hω.2 j l).comp hσ) he

/-- The Gaussian multiplier normalization in the algorithm agrees with
centering each row and dividing by the square root of sample size. -/
theorem rootNLoading_eq_centeredFactor (a : Fin k → Fin n → ℝ) :
    rootNLoading a = centeredFactor a := by
  funext j i
  rw [rootNLoading_eq,centeredFactor,avg_eq]
  ring

private theorem population_psd (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (ψ : Fin k → S → ℝ) (hm : ∀ j, Measurable (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 P) :
    Matrix.PosSemidef (popCov P ψ) := by
  obtain ⟨ω,hω⟩ := (oracle_covariance_ae μ P W ind same law ψ hm h2).exists
  apply psd_of_tendsto _ hω
  intro n
  let A : Matrix (Fin k) (Fin n) ℝ := centeredFactor (observed W ψ n ω)
  have eq : gridCov A = A * A.conjTranspose := by
    ext i j
    simp [gridCov,Matrix.mul_apply,Matrix.conjTranspose_apply]
  change Matrix.PosSemidef (gridCov A)
  exact eq ▸ Matrix.posSemidef_self_mul_conjTranspose A

open DRSelection.Bootstrap

/-- With iid observations, square-integrable oracle contributions and a
mean-square consistent fit, the law of the entire centered multiplier vector
on a fixed grid converges in outer data probability to the Gaussian law
with the oracle population covariance. -/
theorem iid_fitted_grid_multiplier_limit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (ψ : Fin k → S → ℝ) (hm : ∀ j, Measurable (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 P)
    (f : (n : ℕ) → Ω → Fin k → Fin n → ℝ)
    (mf : ∀ n j i, Measurable (fun ω => f n ω j i))
    (fit : TendstoInMeasure μ (fun n ω => meanSqError (f n ω) (observed W ψ n ω)) atTop 0)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i))
    (hi : ∀ n, iIndepFun (w n) (Q n)) (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ hV : Matrix.PosSemidef (popCov P ψ),
      VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
        (fun v j => Real.sqrt n * increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v) (f n d j))
        (gridGaussianLaw hV.sqrt)) := by
  let hV := population_psd μ P W ind same law ψ hm h2
  refine ⟨hV,estimated_grid_multiplier_limit (fun _ => μ) Q w hw hi hN f ⟨_,hV⟩ ?_⟩
  have hd := fitted_covariance_in_probability μ P W ind same law ψ hm h2 f mf fit
  intro ε hε
  simp only [rootNLoading_eq_centeredFactor]
  have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (hd ε hε)
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [ENNReal.toReal_zero] using ht)
  intro n
  apply measureReal_mono (μ := μ)
  intro d hd'
  change ε ≤ dist (gridCov (centeredFactor (f n d))) (popCov P ψ)
  exact le_of_lt hd'

end DRSelection.Inference.GridConsistency
