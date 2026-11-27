import ProbabilityApproximation.Bentkus.Whitening

/-! Population sandwich covariance and normalization of the regression score.
The matrix J is built from coordinate second moments. The normal equation
centers the score, so J is also the coordinate covariance matrix. -/
open MeasureTheory ProbabilityTheory Set InnerProductSpace Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace GenericML.GaussianOLS
noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
abbrev ScoreSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def scoreSecondMatrix (X : Ω → ScoreSpace d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ w, X w i * X w j ∂μ

/-- Directional covariance of a centered random vector from its matrix of
coordinate second moments. -/
theorem covarianceScoreMatrix (X : Ω → ScoreSpace d) (hX : ∀ i, MemLp (fun w => X w i) 2 μ)
    (h0 : ∀ i, (∫ w,X w i ∂μ)=0) (a b : ScoreSpace d) :
    covarianceBilin (μ.map X) a b = a ⬝ᵥ (scoreSecondMatrix μ X) *ᵥ b := by
  have h := covarianceBilin_apply_pi hX a b
  change covarianceBilin (μ.map X) a b = _ at h
  rw [h]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariance_eq_sub (hX i) (hX j), h0 i, h0 j]
  simp only [scoreSecondMatrix,Pi.mul_apply,zero_mul,sub_zero]
  ring

/-- Conditional on training, the inverse Gram transforms the raw score's
second-moment matrix J into the sandwich BJB, where B=Q⁻¹ is self-adjoint. -/
theorem sandwichMapCovariance {ν : Measure (ScoreSpace d)} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (B J : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsHermitian)
    (cov : ∀ a b : ScoreSpace d, covarianceBilin ν a b = a ⬝ᵥ J *ᵥ b)
    (a b : ScoreSpace d) :
    covarianceBilin (ν.map (toEuclideanCLM (𝕜:=ℝ) B)) a b = a ⬝ᵥ (B*J*B) *ᵥ b := by
  let f := toEuclideanCLM (𝕜:=ℝ) B
  have self : f.adjoint = f := by
    apply IsSelfAdjoint.adjoint_eq
    have t := congrArg (toEuclideanCLM (𝕜:=ℝ)) hB.isSelfAdjoint.star_eq
    change star (toEuclideanCLM (𝕜:=ℝ) B) = toEuclideanCLM (𝕜:=ℝ) B
    simpa only [map_star] using t
  rw [covarianceBilin_map hν, show (toEuclideanCLM (𝕜:=ℝ) B).adjoint = _ from self, cov,
    ← inner_toEuclideanCLM, ← inner_toEuclideanCLM]
  rw [← f.adjoint_inner_right, self]
  simp only [f,map_mul,mul_apply_eq_comp]

/-- Whitening the OLS influence score using the population sandwich gives
identity covariance. In coordinates, the fitted score is Q⁻¹Xε. -/
theorem whitenedInfluenceCovariance (X : Ω → ScoreSpace d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosDef) (hX : MemLp X 2 μ)
    (coordinates : ∀ i, MemLp (fun w => X w i) 2 μ) (h0 : ∀ i,(∫ w,X w i ∂μ)=0)
    (hJ : (scoreSecondMatrix μ X).PosDef) (a b : ScoreSpace d) :
    let V := Q⁻¹ * scoreSecondMatrix μ X * Q⁻¹
    let infl := fun w => (toEuclideanCLM (𝕜:=ℝ) Q⁻¹) (X w)
    covarianceBilin (μ.map (fun w => bentkusWhiteningCLM V (infl w))) a b = inner ℝ a b := by
  let B := Q⁻¹
  let J := scoreSecondMatrix μ X
  let V := B*J*B
  let F := toEuclideanCLM (𝕜:=ℝ) B
  let infl := fun w => F (X w)
  have hb : B.IsHermitian := hQ.inv.isHermitian
  have hv : V.PosDef := by
    simpa only [hb.eq] using hJ.conjTranspose_mul_mul_same (B:=B) (mulVec_injective_of_isUnit hQ.inv.isUnit)
  have hν : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).2 hX
  have hF : MemLp infl 2 μ := F.comp_memLp' hX
  have hνF : MemLp id 2 (μ.map infl) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hF.aemeasurable).2 hF
  have mapF : μ.map infl = (μ.map X).map F :=
    (AEMeasurable.map_map_of_aemeasurable F.continuous.measurable.aemeasurable hX.aemeasurable).symm
  haveI : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have covF (u v : ScoreSpace d) :
      covarianceBilin (μ.map infl) u v = u ⬝ᵥ V *ᵥ v := by
    rw [mapF]
    exact sandwichMapCovariance hν B J hb (covarianceScoreMatrix μ X coordinates h0) u v
  have mapW : μ.map (fun w => bentkusWhiteningCLM V (infl w)) =
      (μ.map infl).map (bentkusWhiteningCLM V) :=
    (AEMeasurable.map_map_of_aemeasurable (bentkusWhiteningCLM V).continuous.measurable.aemeasurable hF.aemeasurable).symm
  change covarianceBilin (μ.map (fun w => bentkusWhiteningCLM V (infl w))) a b = inner ℝ a b
  rw [mapW,covarianceBilin_map hνF,adjoint_bentkusWhiteningCLM,covF,← inner_toEuclideanCLM,
    ← (bentkusWhiteningCLM V).adjoint_inner_right,adjoint_bentkusWhiteningCLM,
    bentkusWhiteningCLM_covariance_comp d V hv]

/-- The standardized representative score, with the two matrices chosen as
in the OLS sandwich. All training-dependent quantities are fixed in this law. -/
def sandwichWhiten (Q J : Matrix (Fin d) (Fin d) ℝ) (x : ScoreSpace d) : ScoreSpace d :=
  bentkusWhiteningCLM (Q⁻¹*J*Q⁻¹) ((toEuclideanCLM (𝕜:=ℝ) Q⁻¹) x)

/-- Inputs for the triangular-array CLT are consequences of the population
normal equation and the actual sandwich covariance, for every direction. -/
theorem whitenedScoreCLTInputs (X : Ω → ScoreSpace d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosDef) (hX : MemLp X 2 μ) (normal : ∀ i,(∫ w,X w i ∂μ)=0)
    (hJ : (scoreSecondMatrix μ X).PosDef) :
    let Y := fun w => sandwichWhiten Q (scoreSecondMatrix μ X) (X w)
    MemLp Y 2 μ ∧ (∀ t, (∫ w, ⟪Y w,t⟫_ℝ ∂μ)=0) ∧
      (∀ t, (∫ w, ⟪Y w,t⟫_ℝ^2 ∂μ)=‖t‖^2) := by
  let J := scoreSecondMatrix μ X
  let B := toEuclideanCLM (𝕜:=ℝ) Q⁻¹
  let V := Q⁻¹*J*Q⁻¹
  let W := bentkusWhiteningCLM V
  let Y := fun w => sandwichWhiten Q J (X w)
  have mt : MemLp Y 2 μ := W.comp_memLp' (B.comp_memLp' hX)
  have meanX : (∫ w,X w ∂μ)=0 := by
    ext i
    rw [eval_integral_piLp (fun j => (hX.eval_piLp j).integrable (by norm_num)),normal i]
    rfl
  have meanY : (∫ w,Y w ∂μ)=0 := by
    change (∫ w,W (B (X w)) ∂μ) = 0
    rw [W.integral_comp_comm (B.integrable_comp (hX.integrable (by norm_num))),
      B.integral_comp_comm (hX.integrable (by norm_num)),meanX,map_zero,map_zero]
  have projmean (t : ScoreSpace d) : (∫ w,⟪t,Y w⟫_ℝ ∂μ)=0 := by
    rw [integral_inner (mt.integrable (by norm_num)),meanY,inner_zero_right]
  refine ⟨mt, fun t => by simpa only [real_inner_comm t] using projmean t,?_⟩
  intro t
  have hν : MemLp id 2 (μ.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id mt.aemeasurable).2 mt
  have cov : covarianceBilin (μ.map Y) t t = inner ℝ t t :=
    whitenedInfluenceCovariance μ X Q hQ hX hX.eval_piLp normal hJ t t
  have hmeanlaw : (∫ v,id v ∂(μ.map Y)) = 0 := by
    rw [integral_map mt.aemeasurable aestronglyMeasurable_id]
    exact meanY
  rw [covarianceBilin_apply hν,hmeanlaw] at cov
  simp only [sub_zero] at cov
  rw [integral_map mt.aemeasurable (by fun_prop)] at cov
  simp only [real_inner_comm t,real_inner_self_eq_norm_sq,← sq] at cov
  change (∫ w,⟪Y w,t⟫_ℝ^2 ∂μ)=‖t‖^2
  simpa only [real_inner_comm t] using cov


end
end GenericML.GaussianOLS
