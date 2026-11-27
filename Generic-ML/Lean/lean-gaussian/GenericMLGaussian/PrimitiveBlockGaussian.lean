import GenericMLGaussian.BlockScoreMoments
import GenericMLGaussian.BlockScoreCovariance

/-! Finite-sample score bounds from the independent heterogeneous block
hypotheses. The coefficient and covariance calculations use the same normalized
sum and the same population sandwich multiplier. -/
open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped RealInnerProductSpace
namespace GenericML.BlockScore
open GaussianOLS MatrixStudentization
noncomputable section
universe u
variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable {d g : ℕ}

theorem normalizedScoreTail (hg : 0<g) (U : Fin g → Ω → E d) (h3 : ∀ i, MemLp (U i) 3 P)
    (ind : iIndepFun U P) (normal : ∑ i, meanScore P U i = 0)
    {C H : ℝ} (moment : (∑ i, ∫ w, ‖U i w‖^3 ∂P)/(g:ℝ) ≤ C) (hH : 0<H) :
    P.real {w | H ≤ ‖normalizedSum U w‖} ≤ (d:ℝ)*(1+8*C)/H^2 := by
  have h2 (i) : MemLp (U i) 2 P := (h3 i).mono_exponent (by norm_num)
  have zs := normalizedSum_memLp P U h2
  have ident := normalizedSecondMatrix P U h2 ind normal
  have entry (j : Fin d) : (∫ w, normalizedSum U w j ^ 2 ∂P) ≤ 1+8*C := by
    have b := blockCov_entry P hg U h3 moment j j
    rw [← ident] at b
    simpa only [scoreSecondMatrix,← sq] using (le_abs_self _).trans b
  have second : (∫ w, ‖normalizedSum U w‖^2 ∂P) ≤ (d:ℝ)*(1+8*C) := by
    simp only [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum univ (fun j _ => (zs.eval_piLp j).integrable_sq)]
    simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _ => entry j)
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=P)
    (f:=fun w => ‖normalizedSum U w‖^2) (ae_of_all _ (fun w => sq_nonneg _))
    (zs.integrable_norm_pow' (p:=2)) (H^2)
  have incl : {w | H ≤ ‖normalizedSum U w‖} ⊆ {w | H^2 ≤ ‖normalizedSum U w‖^2} :=
    fun _ h => pow_le_pow_left₀ hH.le h 2
  apply (le_div_iff₀ (sq_pos_of_pos hH)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono incl) (sq_nonneg _)).trans (mark.trans second)

theorem conditioned_mono {A : Mat d} {B C c : ℝ} (h : A ∈ conditioned d B c) (bc : B ≤ C) :
    A ∈ conditioned d C c := by
  refine ⟨?_,h.2⟩
  intro j _ k _
  exact ⟨(neg_le_neg bc).trans (h.1 j trivial k trivial).1, (h.1 j trivial k trivial).2.trans bc⟩

local instance {d : ℕ} : Convexity.ConvexSpace ℝ (E d) := Convexity.ConvexSpace.ofModule

/-- In fixed dimension the constant is uniform in the row law, the number
of blocks, their individual means and the population Gram. The block covariance
is computed from the score law. Only the sum of the means has to vanish. -/
theorem primitiveScoreGaussian (d : ℕ) (hd : 0<d) {C c B : ℝ} (hc : 0<c) :
    ∃ K : ℝ, ∀ {g : ℕ} (_ : 0<g) {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (U : Fin g → Ω → E d) (Q : Mat d)
      (_ : ∀ i, MemLp (U i) 3 P) (_ : iIndepFun U P) (_ : ∑ i, meanScore P U i = 0)
      (_ : (∑ i, ∫ w, ‖U i w‖^3 ∂P)/(g:ℝ) ≤ C) (_ : Q ∈ conditioned d B c)
      (_ : ∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤ dotProduct (star v) (blockCov P U *ᵥ v))
      (A : Set (E d)) (_ : MeasurableSet A) (_ : Convexity.IsConvexSet ℝ A),
      |P.real {w | white Q (blockCov P U) (normalizedSum U w) ∈ A} - (stdGaussian (E d)).real A|
        ≤ K/Real.sqrt g := by
  let Cmax := max B (1+8*C)
  obtain ⟨L,L0,lb⟩ := populationOperatorBounds d Cmax c hc
  obtain ⟨D,_,hb⟩ := HeterogeneousScores.blockScoreGaussian.{u}
  refine ⟨D*(d:ℝ)^(1/4:ℝ)*(L^3*(8*C)), ?_⟩
  intro g hg Ω _ P _ U Q h3 indep cent moment gram lower A hA convex
  let J := blockCov P U
  let F := white Q J
  let Z := centered P U
  let V := fun i w => F (Z i w)
  let X := fun i w => (Real.sqrt (g:ℝ))⁻¹ • V i w
  have memb := blockCov_conditioned P hg U h3 moment lower
  have gJ := conditioned_mono memb (le_max_right B _)
  have gQ := conditioned_mono gram (le_max_left B (1+8*C))
  have bound : ‖F‖ ≤ L := (lb (Q,J) ⟨gQ,gJ⟩).2.2
  have cz (i) : MemLp (Z i) 3 P := centered_memLp P U h3 i
  have v3 (i) : MemLp (V i) 3 P := F.comp_memLp' (cz i)
  have x3 (i) : MemLp (X i) 3 P := (v3 i).const_smul ((Real.sqrt (g:ℝ))⁻¹)
  have vi : iIndepFun X P := (centered_independent P U indep).comp
    (fun _ x => (Real.sqrt (g:ℝ))⁻¹ • F x) (fun _ => F.continuous.measurable.const_smul ((Real.sqrt (g:ℝ))⁻¹))
  have allzero (i) : (∫ w, X i w ∂P) = 0 := by
    change (∫ w, (Real.sqrt (g:ℝ))⁻¹ • F (Z i w) ∂P) = 0
    rw [integral_smul, F.integral_comp_comm ((cz i).integrable (by norm_num)),
      show (∫ w, Z i w ∂P)=0 from centered_zero P U (fun i => (h3 i).integrable (by norm_num)) i,
      map_zero,smul_zero]
  have vbound (i) : (∫ w, ‖V i w‖^3 ∂P) ≤ L^3 * ∫ w, ‖Z i w‖^3 ∂P := by
    have point (w) : ‖V i w‖^3 ≤ L^3 * ‖Z i w‖^3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((F.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) _
    have h := integral_mono ((v3 i).integrable_norm_pow' (p:=3))
      (((cz i).integrable_norm_pow' (p:=3)).const_mul (L^3)) point
    rwa [integral_const_mul] at h
  have vb : (∑ i, ∫ w, ‖V i w‖^3 ∂P)/(g:ℝ) ≤ L^3*(8*C) := by
    have h := sum_le_sum (s:=univ) (fun i _ => vbound i)
    rw [← mul_sum] at h
    have z := div_le_div_of_nonneg_right h (Nat.cast_nonneg g : (0:ℝ) ≤ g)
    rw [mul_div_assoc] at z
    exact z.trans (mul_le_mul_of_nonneg_left (centeredThirdAverage P U h3 moment) (pow_nonneg L0 3))
  have same : (fun w => ∑ i, X i w) = fun w => F (normalizedSum U w) := by
    rw [← normalizedSum_centered P U cent]
    funext w
    simp only [normalizedSum,map_smul,map_sum,X,V,Z,Finset.smul_sum]
  have cov (a b) : covarianceBilin (P.map (fun w => ∑ i, X i w)) a b = inner ℝ a b := by
    rw [same]
    exact normalized_whiten_covariance P U (fun i => (h3 i).mono_exponent (by norm_num)) indep cent Q
      (posDef_of_conditioned hc gram) (posDef_of_conditioned hc memb) a b
  have be := hb hd hg P V (L^3*(8*C)) X (fun _ _ => rfl) vb x3 vi allzero cov A hA convex
  change |P.real ((fun w => ∑ i, X i w) ⁻¹' A) - _| ≤ _ at be
  rw [same] at be
  exact be.trans_eq (by ring)

end
end GenericML.BlockScore
