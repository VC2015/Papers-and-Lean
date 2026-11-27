import GridGaussianCoupling
import MatrixRootContinuity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

open MeasureTheory ProbabilityTheory Filter Set Matrix
open DRSelection.Bootstrap
open scoped NNReal Topology Matrix ComplexOrder
noncomputable section
namespace DRSelection.Inference

abbrev GridPSD (k : ℕ) := {S : Matrix (Fin k) (Fin k) ℝ // S.PosSemidef}

private theorem gridCov_eq_gram {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    gridCov A = A * Aᴴ := by ext i j; simp [gridCov,Matrix.mul_apply,Matrix.conjTranspose_apply]

private theorem gridCov_posSemidef {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    Matrix.PosSemidef (gridCov A) := by
  rw [gridCov_eq_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose A

private theorem gridCov_psd_root {k : ℕ} (S : GridPSD k) : gridCov S.property.sqrt = S.val := by
  rw [gridCov_eq_gram,S.property.posSemidef_sqrt.isHermitian,S.property.sqrt_mul_self]

/-- Given the conditional covariance, a fixed-width symmetric square root gives
the same simultaneous law as the original observation-by-grid loading matrix. -/
theorem gridGaussianLaw_root {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) :
    gridGaussianLaw A = gridGaussianLaw (gridCov_posSemidef A).sqrt :=
  gridGaussianLaw_eq_of_cov A _ (gridCov_psd_root ⟨_,gridCov_posSemidef A⟩).symm

/-- For the entire grid vector, convergence of the covariance in outer data
probability implies conditional bounded-Lipschitz convergence. The limit covariance
can be singular. The number of columns of the sample factor can grow with n. -/
theorem grid_gaussian_conditional_limit {k : ℕ}
    {D W : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]
    (X : ∀ n, D n → W n → (Fin k → ℝ)) (hm : ∀ n d, AEMeasurable (X n d) (Q n))
    (A : ∀ n, D n → Matrix (Fin k) (Fin n) ℝ)
    (hN : ∀ n d, (Q n).map (X n d) = gridGaussianLaw (A n d))
    (V : GridPSD k)
    (hcov : VanishesInOuterProbability P (fun n d =>
      dist (gridCov (A n d)) (fun i j => V.val i j))) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (X n d) (gridGaussianLaw V.property.sqrt)) := by
  letI : MetricSpace (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (MetricSpace (Fin k → Fin k → ℝ))
  let F := fun S : GridPSD k => gridCouplingBound S.property.sqrt V.property.sqrt
  have hc : Continuous F := (continuous_gridCouplingBound V.property.sqrt).comp continuous_psd_sqrt
  have hz : F V = 0 := gridCouplingBound_self _
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := V)) ε hε
  have sub (n : ℕ) : {d | ε < lawGap (Q n) (X n d) (gridGaussianLaw V.property.sqrt)} ⊆
      {d | δ/2 < dist (gridCov (A n d)) (fun i j => V.val i j)} := by
    intro d he
    by_contra! hh
    change ¬ δ/2 < dist (gridCov (A n d)) (fun i j => V.val i j) at hh
    let S : GridPSD k := ⟨_,gridCov_posSemidef (A n d)⟩
    have hdist : dist S V < δ := by change dist (gridCov (A n d)) (fun i j => V.val i j) < δ; linarith
    have hsmall := hd hdist
    rw [hz,Real.dist_eq,sub_zero] at hsmall
    have hL : (Q n).map (X n d) = gridGaussianLaw S.property.sqrt :=
      (hN n d).trans (gridGaussianLaw_root (A n d))
    have hb := lawGap_le_gridCouplingBound (Q n) (X n d) (hm n d) S.property.sqrt V.property.sqrt hL
    exact (not_lt_of_ge (le_trans hb ((le_abs_self _).trans hsmall.le))) he
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono (sub n))
    (hcov (δ/2) (by linarith))

/-- On a sample of n observations, these loadings already include the normalization
of the root-n estimator error. With the fitted influence values held fixed, the
conditional covariance is their centered empirical Gram matrix. -/
noncomputable def rootNLoading {k n : ℕ} (a : Fin k → Fin n → ℝ) (j : Fin k) (i : Fin n) : ℝ :=
  (n:ℝ)⁻¹ * (Real.sqrt n * a j i - (n:ℝ)⁻¹ * ∑ l, Real.sqrt n * a j l)

theorem rootNLoading_eq {k n : ℕ} (a : Fin k → Fin n → ℝ) (j : Fin k) (i : Fin n) :
    rootNLoading a j i = (Real.sqrt n)⁻¹ * (a j i - (n:ℝ)⁻¹ * ∑ l, a j l) := by
  by_cases hn : n = 0
  · subst n; exact Fin.elim0 i
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
  unfold rootNLoading
  rw [← Finset.mul_sum]
  field_simp [hs,hn']
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    congrArg (fun x : ℝ => x * a j i * n) (Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)),
    congrArg (fun x : ℝ => x * ∑ l, a j l) (Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n))]

/-- The feasible centered Gaussian multiplier vector on a fixed finite grid.
The coefficients may be estimates depending on the entire sample. The sole
asymptotic input is consistency of their centered empirical covariance. -/
theorem estimated_grid_multiplier_limit {k : ℕ}
    {D W : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → W n → ℝ) (hw : ∀ n i, Measurable (w n i))
    (hi : ∀ n, iIndepFun (w n) (Q n)) (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (a : ∀ n, D n → Fin k → Fin n → ℝ) (V : GridPSD k)
    (hcov : VanishesInOuterProbability P (fun n d =>
      dist (gridCov (rootNLoading (a n d))) (fun i j => V.val i j))) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n)
      (fun ω j => Real.sqrt n * increment (fun i => w n i ω - (n:ℝ)⁻¹ * ∑ l, w n l ω) (a n d j))
      (gridGaussianLaw V.property.sqrt)) := by
  apply grid_gaussian_conditional_limit P Q _ _ (fun n d => rootNLoading (a n d)) _ V hcov
  · intro n d
    apply Measurable.aemeasurable
    apply measurable_pi_lambda
    intro j
    unfold increment
    fun_prop
  · intro n d
    have h := centered_grid_law (Q n) (w n) (hw n) (hi n) (hN n)
      (fun j i => Real.sqrt n * a n d j i)
    convert h using 2
    funext ω j
    simp only [increment,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

end DRSelection.Inference
