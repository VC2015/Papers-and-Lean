import GenericMLGaussian.BlockScoreDefinitions

/-! Conditional independence eliminates the cross-block covariances. This
identifies the covariance to which the population sandwich standardizer applies. -/
open MeasureTheory ProbabilityTheory Finset Set Matrix
open scoped RealInnerProductSpace
namespace GenericML.BlockScore
open GaussianOLS MatrixStudentization
noncomputable section
variable {d g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem normalizedSum_memLp (U : Fin g → Ω → E d) {p : ENNReal}
    (h : ∀ i, MemLp (U i) p P) : MemLp (normalizedSum U) p P :=
  (memLp_finsetSum univ (fun i _ => h i)).const_smul ((Real.sqrt (g:ℝ))⁻¹)

omit [IsProbabilityMeasure P] in
theorem normalizedSum_zero (U : Fin g → Ω → E d) (h : ∀ i, Integrable (U i) P)
    (h0 : ∑ i, meanScore P U i = 0) : (∫ w, normalizedSum U w ∂P) = 0 := by
  unfold normalizedSum
  rw [integral_smul, integral_finsetSum _ (fun i _ => h i), show (∑ i, ∫ w,U i w ∂P) = 0 from h0,smul_zero]

theorem coord_zero (Z : Ω → E d) (h : MemLp Z 2 P) (h0 : (∫ w,Z w ∂P) = 0) (j : Fin d) :
    (∫ w, Z w j ∂P) = 0 := by
  rw [← eval_integral_piLp (fun i => (h.eval_piLp i).integrable (by norm_num)) j, h0]
  rfl

omit [MeasurableSpace Ω] in
private theorem coord_sum (U : Fin g → Ω → E d) (w : Ω) (k : Fin d) :
    normalizedSum U w k = (Real.sqrt (g:ℝ))⁻¹ * ∑ i, U i w k := by
  simp only [normalizedSum,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply]

theorem normalizedSecondMatrix (U : Fin g → Ω → E d) (h2 : ∀ i, MemLp (U i) 2 P)
    (ind : iIndepFun U P) (normal : ∑ i, meanScore P U i = 0) :
    scoreSecondMatrix P (normalizedSum U) = blockCov P U := by
  let Z := centered P U
  have hZ := centered_memLp P U h2
  have zi := centered_independent P U ind
  have eZ (i j) : (∫ w, Z i w j ∂P) = 0 :=
    coord_zero P (Z i) (hZ i) (centered_zero P U (fun k => (h2 k).integrable (by norm_num)) i) j
  have hs := normalizedSum_memLp P U h2
  have zs := coord_zero P (normalizedSum U) hs (normalizedSum_zero P U
    (fun i => (h2 i).integrable (by norm_num)) normal)
  have same := normalizedSum_centered P U normal
  ext j k
  have cov := covariance_eq_sub (hs.eval_piLp j) (hs.eval_piLp k)
  rw [zs j,zs k] at cov
  simp only [zero_mul,sub_zero,Pi.mul_apply] at cov
  change (∫ w, normalizedSum U w j * normalizedSum U w k ∂P) = _
  rw [← cov, ← same]
  change covariance (fun w => normalizedSum Z w j) (fun w => normalizedSum Z w k) P = _
  simp only [coord_sum, covariance_const_mul_left, covariance_const_mul_right]
  rw [covariance_fun_sum_fun_sum (fun i => (hZ i).eval_piLp j) (fun i => (hZ i).eval_piLp k)]
  have diag (i : Fin g) :
      (∑ l, covariance (fun w => Z i w j) (fun w => Z l w k) P) =
        ∫ w, Z i w j * Z i w k ∂P := by
    rw [Finset.sum_eq_single i]
    · rw [covariance_eq_sub ((hZ i).eval_piLp j) ((hZ i).eval_piLp k), eZ i j,zero_mul,sub_zero]
      rfl
    · intro l _ hl
      exact ((zi.indepFun hl.symm).comp
        ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable)
        ((EuclideanSpace.proj (𝕜:=ℝ) k).continuous.measurable)).covariance_eq_zero
          ((hZ i).eval_piLp j) ((hZ l).eval_piLp k)
    · simp
  rw [show (∑ i, ∑ l, covariance (fun w => Z i w j) (fun w => Z l w k) P) = _ from sum_congr rfl fun i _ => diag i]
  unfold blockCov
  change _ = (∑ i, ∫ w, Z i w j * Z i w k ∂P)/(g:ℝ)
  rw [← mul_assoc,← sq,inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem normalized_whiten_covariance (U : Fin g → Ω → E d) (h2 : ∀ i, MemLp (U i) 2 P)
    (ind : iIndepFun U P) (normal : ∑ i, meanScore P U i = 0) (Q : Mat d) (hQ : Q.PosDef)
    (hJ : (blockCov P U).PosDef) (a b : E d) :
    covarianceBilin (P.map (fun w => white Q (blockCov P U) (normalizedSum U w))) a b = inner ℝ a b := by
  have Z := normalizedSum_memLp P U h2
  have cent := coord_zero P (normalizedSum U) Z (normalizedSum_zero P U
    (fun i => (h2 i).integrable (by norm_num)) normal)
  have cov := normalizedSecondMatrix P U h2 ind normal
  have h := whitenedInfluenceCovariance P (normalizedSum U) Q hQ Z Z.eval_piLp cent (cov ▸ hJ) a b
  rw [cov] at h
  unfold white multiplier sandwich invRoot psdRoot
  rw [hQ.inv.isHermitian.eq,map_mul]
  exact h

end
end GenericML.BlockScore
