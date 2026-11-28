import ExtremalQR.FeasibleJoint
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.GaussianTarget
noncomputable section

/-- Scalar projection of a Gaussian law specified by its finite-dimensional
characteristic function, allowing zero variance. -/
theorem gaussian_linear_image {d : ℕ} (G : ProbabilityMeasure (Fin d → ℝ))
    (D : Fin d → Fin d → ℝ)
    (gauss : ∀ a : Fin d → ℝ, (∫ v : Fin d → ℝ, Complex.exp ((↑(∑ i, v i*a i):ℂ)*Complex.I) ∂G) =
      Complex.exp (-(↑(∑ i, ∑ j, (a i*a j)*D i j):ℂ)/2))
    (a : Fin d → ℝ) (σ : ℝ) (nonneg : 0 ≤ σ)
    (var : (∑ i, ∑ j, (a i*a j)*D i j) = σ) :
    G.toMeasure.map (fun v => ∑ i, v i*a i) = gaussianReal 0 σ.toNNReal := by
  let h := fun v : Fin d → ℝ => ∑ i, v i*a i
  have mh : Measurable h := by dsimp [h]; fun_prop
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real,integral_map mh.aemeasurable, charFun_gaussianReal]
  · have form (v : Fin d → ℝ) : (t:ℂ)*(↑(h v):ℂ) = ↑(∑ i, v i*(t*a i)) := by
      dsimp [h]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    change (∫ v, Complex.exp ((t:ℂ)*↑(h v)*Complex.I) ∂G) = _
    simp_rw [form]
    rw [gauss]
    have eq : (∑ i, ∑ j, ((t*a i)*(t*a j))*D i j) = t^2*σ := by
      rw [← var]; simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [eq]
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,Complex.ofReal_mul,Complex.ofReal_pow,Real.coe_toNNReal _ nonneg]
    congr 1; ring
  · apply Continuous.aestronglyMeasurable; fun_prop

/-- Contraction of the covariance (5.8) for scalar projections at their
respective levels. The two factors are the design quadratic form and the
covariance kernel of the level multipliers. -/
theorem level_covariance_contraction {k d : ℕ} (l : Fin k → ℝ) (hl : ∀ i, 0 < l i)
    (b : Fin k → ℝ) (a : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :
    let idx := (@finProdFinEquiv k d).symm
    let h := fun u => b (idx u).1/Real.sqrt (l (idx u).1)*a (idx u).2
    let D := fun u v => M (idx u).2 (idx v).2*min (l (idx u).1) (l (idx v).1)/
      Real.sqrt (l (idx u).1*l (idx v).1)
    (∑ u, ∑ v, (h u*h v)*D u v) =
      (∑ i, ∑ j, (a i*a j)*M i j)*(∑ i, ∑ j, b i*b j*(min (l i) (l j)/(l i*l j))) := by
  intro idx h D
  let N := fun i j => b i*b j*(min (l i) (l j)/(l i*l j))
  let W := fun i j => a i*a j*M i j
  have separate u v : (h u*h v)*D u v = N (idx u).1 (idx v).1*W (idx u).2 (idx v).2 := by
    dsimp only [h,D,W,N]
    rw [Real.sqrt_mul (hl _).le]
    have hi := Real.sq_sqrt (hl (idx u).1).le
    have hj := Real.sq_sqrt (hl (idx v).1).le
    field_simp [(hl _).ne',(Real.sqrt_pos.mpr (hl _)).ne']
    ring_nf
    simp only [hi,hj]
  simp_rw [separate]
  have sum (f : (Fin k × Fin d) → ℝ) : (∑ u, f (idx u)) = ∑ i, ∑ j, f (i,j) :=
    (idx.sum_comp f).trans (Fintype.sum_prod_type f)
  have inner u : (∑ v, N (idx u).1 (idx v).1*W (idx u).2 (idx v).2) =
      (∑ i, N (idx u).1 i)*(∑ j, W (idx u).2 j) := by
    rw [sum (fun v => N (idx u).1 v.1*W (idx u).2 v.2),Finset.sum_mul_sum]
  simp_rw [inner]
  rw [sum (fun u => (∑ i, N u.1 i)*(∑ j, W u.2 j))]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  ring
end
end ExtremalQR.GaussianTarget
