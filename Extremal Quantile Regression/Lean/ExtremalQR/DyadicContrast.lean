import ExtremalQR.GaussianContrast
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
private abbrev V (d : ℕ) := Fin d → ℝ
noncomputable def dyadicLevel : Fin 3 → ℝ := ![1,2,4]
theorem dyadicLevel_pos (i) : 0 < dyadicLevel i := by fin_cases i <;> norm_num [dyadicLevel]

noncomputable def dyadicScoreContrast {d : ℕ} (H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ)) (c t : ℝ) (m : V d) (v : V (3*d)) : ℝ :=
  let proj := fun i : Fin 3 => designFunctional m (blockInverse (k := 3) H c v i)/Real.sqrt (dyadicLevel i)
  show ℝ from -(proj 0-(1+t)*proj 1+t*proj 2)/Real.log 2

/-- The quadratic form μ'Q_H⁻¹Q_XQ_H⁻¹μ, in coordinates of the
inverse Hessian. The covariance M is the second moment of the design. -/
noncomputable def pickandsDesignFactor {d : ℕ} (H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ)) (m : V d)
    (M : Fin d → Fin d → ℝ) : ℝ :=
  let b := fun i => designFunctional m (H.symm (designFunctional (Pi.single i 1)))
  ∑ i, ∑ j, (b i*b j)*M i j

theorem dyadic_contrast_gaussian {d : ℕ} (H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ)) (m : V d)
    (M : Fin d → Fin d → ℝ) (G : ProbabilityMeasure (V (3*d))) (ξ : ℝ) :
    let l := dyadicLevel
    let idx := (@finProdFinEquiv 3 d).symm
    let D := fun u v => M (idx u).2 (idx v).2*min (l (idx u).1) (l (idx v).1)/Real.sqrt (l (idx u).1*l (idx v).1)
    (∀ a : V (3*d), (∫ v : V (3*d), Complex.exp ((↑(∑ j, v j*a j):ℂ)*Complex.I) ∂G) =
      Complex.exp (-(↑(∑ i, ∑ j, (a i*a j)*D i j):ℂ)/2)) →
    let π := pickandsDesignFactor H m M
    let σ := if ξ = 0 then 3*π/(4*(Real.log 2)^4)
      else π*(ξ^2*(2^((2:ℝ)*ξ+1)+1))/(2*((2:ℝ)^ξ-1)*Real.log 2)^2
    G.toMeasure.map (dyadicScoreContrast H (Intermediate.curvature 2 ξ) ((2:ℝ)^(-ξ)) m) = gaussianReal 0 σ.toNNReal := by
  intro l idx D law π σ
  let t := (2:ℝ)^(-ξ)
  let c := Intermediate.curvature 2 ξ
  let F := (designFunctional m).comp (inverseScore H c)
  let b := fun i => F (Pi.single i 1)
  let w : Fin 3 → ℝ := ![-1/Real.log 2,(1+t)/Real.log 2,-t/Real.log 2]
  let h := fun u => w (idx u).1/Real.sqrt (l (idx u).1)*b (idx u).2
  have linear (v : V d) : F v = ∑ i, v i*b i := by
    have decomp : v = ∑ i, v i • (Pi.single i 1 : V d) := by
      ext j; simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
    conv_lhs => rw [decomp]
    simp only [map_sum,map_smul,smul_eq_mul,b]
  have rep : dyadicScoreContrast H c t m = fun v => ∑ u, v u*h u := by
    funext v
    have block (i : Fin 3) : designFunctional m (blockInverse H c v i) =
        ∑ j, v (finProdFinEquiv (i,j))*b j := linear _
    have sum (f : (Fin 3 × Fin d) → ℝ) : (∑ u, f (idx u)) = ∑ i, ∑ j, f (i,j) :=
      (idx.sum_comp f).trans (Fintype.sum_prod_type f)
    have rwSum : (∑ u, v u*h u) = ∑ i, ∑ j, v (finProdFinEquiv (i,j))*(w i/Real.sqrt (l i)*b j) := by
      simpa only [h,idx,Equiv.apply_symm_apply] using sum (fun u => v (finProdFinEquiv u)*(w u.1/Real.sqrt (l u.1)*b u.2))
    have eq i j : v (finProdFinEquiv (i,j))*(w i/Real.sqrt (l i)*b j) =
        w i/Real.sqrt (l i)*(v (finProdFinEquiv (i,j))*b j) := by ring
    simp only [dyadicScoreContrast,block,rwSum,eq,← Finset.mul_sum,Fin.sum_univ_three,l,
      show w 0 = -1/Real.log 2 from rfl,show w 1 = (1+t)/Real.log 2 from rfl,show w 2 = -t/Real.log 2 from rfl]
    ring
  let b₀ := fun i => designFunctional m (H.symm (designFunctional (Pi.single i 1)))
  have bi i : b i = -c⁻¹*b₀ i := by
    change designFunctional m (H.symm ((-c⁻¹) • designFunctional (Pi.single i 1))) = _
    simp only [map_smul,smul_eq_mul,b₀]
  have dim : (∑ i, ∑ j, b i*b j*M i j) = π/c^2 := by
    simp only [bi,π,pickandsDesignFactor,Finset.sum_div,b₀]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have grid : (∑ i, ∑ j, w i*w j*(min (l i) (l j)/(l i*l j))) = (2+t^2)/(4*(Real.log 2)^2) := by
    simp [w,l,dyadicLevel,Fin.sum_univ_three]
    norm_num; ring
  have var : (∑ u, ∑ v, (h u*h v)*D u v) = σ := by
    rw [show (∑ u, ∑ v, (h u*h v)*D u v) = _ from GaussianTarget.level_covariance_contraction l dyadicLevel_pos w b M,dim,grid]
    dsimp only [σ]
    rw [← Spacings.variance_from_intermediate ξ π]
    by_cases hz : ξ = 0
    · simp [hz,c,Intermediate.curvature,t]; ring
    · simp only [c,Intermediate.curvature,if_neg hz,t]
      by_cases one : (2:ℝ)^(-ξ)-1 = 0
      · simp [one]
      · field_simp [hz,one,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have nonneg : 0 ≤ σ := by
    have bd : ‖∫ v : V (3*d), Complex.exp ((↑(∑ i, v i*h i):ℂ)*Complex.I) ∂G‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans_eq (by simp only [Complex.norm_exp_ofReal_mul_I,integral_const,measureReal_univ_eq_one,one_smul])
    rw [law,var,Complex.norm_exp] at bd
    simp [Real.exp_le_one_iff] at bd
    linarith
  rw [rep]
  exact GaussianTarget.gaussian_linear_image G D law h σ nonneg var
end ExtremalQR.Curvature.IntermediateSample
