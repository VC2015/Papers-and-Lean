import GenericML.ScoreStability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Population prediction criteria for choosing a CATE proxy. The BLP criterion
uses the magnitude of the association. For a finite partition, the group means
are orthogonal to their residual and explain a computable second moment. -/
open MeasureTheory ProbabilityTheory Finset Set
namespace GenericML.ModelSelection
noncomputable section
open ScoreStability
variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

/-- Pearson correlation, expressed using the centered covariance of the BLP. -/
def correlation (τ S : Z → ℝ) : ℝ :=
  (∫ z, deviation μ τ z * deviation μ S z ∂μ) /
    (Real.sqrt (variance τ μ) * Real.sqrt (variance S μ))

def blpCriterion (τ S : Z → ℝ) : ℝ := |slope μ τ S|^2 * variance S μ

omit [IsProbabilityMeasure μ] in
/-- With positive variances, the predicted variance is squared correlation
multiplied by the same CATE variance for every competing proxy. -/
theorem blpCriterion_eq (τ S : Z → ℝ) (vτ : 0 < variance τ μ) (vS : 0 < variance S μ) :
    blpCriterion μ τ S = correlation μ τ S ^ 2 * variance τ μ := by
  rw [blpCriterion,sq_abs,slope,correlation,div_pow,div_pow,mul_pow,
    Real.sq_sqrt vτ.le,Real.sq_sqrt vS.le]
  field_simp [vτ.ne',vS.ne']
  ring

omit [IsProbabilityMeasure μ] in
theorem blpCriterion_rank (τ S T : Z → ℝ) (vτ : 0 < variance τ μ)
    (vS : 0 < variance S μ) (vT : 0 < variance T μ) :
    blpCriterion μ τ S ≤ blpCriterion μ τ T ↔ |correlation μ τ S| ≤ |correlation μ τ T| := by
  rw [blpCriterion_eq μ _ _ vτ vS,blpCriterion_eq μ _ _ vτ vT,
    mul_le_mul_right vτ, ← sq_abs (correlation μ τ S), ← sq_abs (correlation μ τ T)]
  exact sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)

omit [IsProbabilityMeasure μ] in
/-- For every nonconstant square-integrable effect, the effect itself and its
negative tie under the criterion, with correlations +1 and −1 respectively. -/
theorem signReversal (τ : Z → ℝ) (hτ : MemLp τ 2 μ) (vτ : 0 < variance τ μ) :
    correlation μ τ τ = 1 ∧ correlation μ τ (-τ) = -1 ∧
      blpCriterion μ τ τ = blpCriterion μ τ (-τ) := by
  have self : (∫ z, deviation μ τ z * deviation μ τ z ∂μ) = variance τ μ := by
    rw [variance_eq_integral hτ.1.aemeasurable]; simp only [deviation,sq]
  have dev z : deviation μ (-τ) z = -deviation μ τ z := by
    simp [deviation, integral_neg]; ring
  have vn : variance (-τ) μ = variance τ μ := by
    have eq : -τ = (-1:ℝ) • τ := by ext z; simp
    rw [eq,variance_smul]; ring
  have cp : correlation μ τ τ = 1 := by
    rw [correlation,self,Real.mul_self_sqrt vτ.le,div_self vτ.ne']
  have cn : correlation μ τ (-τ) = -1 := by
    simp only [correlation,vn,dev,mul_neg,integral_neg,self,Real.mul_self_sqrt vτ.le,
      neg_div,div_self vτ.ne']
  refine ⟨cp,cn,?_⟩
  rw [blpCriterion_eq μ _ _ vτ vτ,blpCriterion_eq μ _ _ vτ (vn.symm ▸ vτ),cp,cn]
  norm_num

/-- With an intercept, the reduction in CATE mean squared error relative to
predicting its mean equals the BLP criterion. Thus the usual centered
R-squared is the squared correlation for a nonconstant effect and proxy. -/
theorem blpR2 (τ S : Z → ℝ) (hτ : MemLp τ 2 μ) (hS : MemLp S 2 μ)
    (vτ : 0 < variance τ μ) (vS : 0 < variance S μ) :
    1-(∫ z, (deviation μ τ z - slope μ τ S * deviation μ S z)^2 ∂μ)/variance τ μ =
      correlation μ τ S ^ 2 := by
  let t := deviation μ τ
  let x := deviation μ S
  let b := slope μ τ S
  have ht : MemLp t 2 μ := hτ.sub (memLp_const _)
  have hx : MemLp x 2 μ := hS.sub (memLp_const _)
  have tx : Integrable (fun z => t z*x z) μ := ht.integrable_mul hx
  have vt : (∫ z, (t z)^2 ∂μ) = variance τ μ := (variance_eq_integral hτ.1.aemeasurable).symm
  have vx : (∫ z, (x z)^2 ∂μ) = variance S μ := (variance_eq_integral hS.1.aemeasurable).symm
  have cov : (∫ z,t z*x z ∂μ) = b*variance S μ := (div_mul_cancel₀ _ vS.ne').symm
  have exp z : (t z-b*x z)^2 = (t z)^2-(t z*x z)*(2*b)+(x z)^2*b^2 := by ring
  have diff : Integrable (fun z => (t z)^2-(t z*x z)*(2*b)) μ :=
    ht.integrable_sq.sub (tx.mul_const _)
  have loss : (∫ z, (t z-b*x z)^2 ∂μ) = variance τ μ - blpCriterion μ τ S := by
    simp_rw [exp]
    rw [integral_add diff (hx.integrable_sq.mul_const _),
      integral_sub ht.integrable_sq (tx.mul_const _),integral_mul_const,integral_mul_const,
      vt,vx,cov,blpCriterion,sq_abs]
    change _ = variance τ μ - b^2*variance S μ
    ring
  change 1-(∫ z, (t z-b*x z)^2 ∂μ)/variance τ μ = _
  rw [loss,blpCriterion_eq μ τ S vτ vS]
  field_simp [vτ.ne']

section Groups
variable {G : Type*} [Fintype G] (g : Z → G)

def cell (k : G) : Set Z := {z | g z = k}
def groupMean (τ : Z → ℝ) (k : G) : ℝ := (∫ z in cell g k, τ z ∂μ)/μ.real (cell g k)
def groupCriterion (τ : Z → ℝ) : ℝ := ∑ k, μ.real (cell g k) * (groupMean μ g τ k)^2

omit [IsProbabilityMeasure μ] in
/-- Split an integral by the observed group. The index makes the partition
exhaustive and prevents overlap, even when a cell has zero probability. -/
private theorem cellIntegral (h : G → Z → ℝ) (mg : ∀ k, MeasurableSet (cell g k))
    (ih : ∀ k, Integrable (h k) μ) :
    (∫ z, h (g z) z ∂μ) = ∑ k, ∫ z in cell g k, h k z ∂μ := by
  classical
  have eq z : h (g z) z = ∑ k, (cell g k).indicator (h k) z := by
    simp [cell,Set.indicator_apply]
  simp_rw [eq]
  rw [integral_finset_sum _ (fun k _ => (ih k).indicator (mg k))]
  exact sum_congr rfl (fun k _ => integral_indicator (mg k))

/-- The fitted second moment is the probability-weighted sum of squared GATEs. -/
theorem groupSecondMoment (τ : Z → ℝ) (mg : ∀ k, MeasurableSet (cell g k)) :
    (∫ z, (groupMean μ g τ (g z))^2 ∂μ) = groupCriterion μ g τ := by
  rw [cellIntegral μ g (fun k _ => (groupMean μ g τ k)^2) mg (fun _ => integrable_const _)]
  simp [groupCriterion,setIntegral_const,smul_eq_mul]

omit [IsProbabilityMeasure μ] in
/-- Cells of equal probability give each squared group effect the same weight. -/
theorem equalGroupCriterion (τ : Z → ℝ)
    (equal : ∀ k, μ.real (cell g k) = 1/(Fintype.card G:ℝ)) :
    groupCriterion μ g τ = (1/(Fintype.card G:ℝ)) * ∑ k, (groupMean μ g τ k)^2 := by
  simp [groupCriterion,equal,mul_sum]

omit [Fintype G] in
private theorem groupMean_mass (τ : Z → ℝ) (k : G) :
    μ.real (cell g k) * groupMean μ g τ k = ∫ z in cell g k, τ z ∂μ := by
  by_cases null : μ.real (cell g k) = 0
  · rw [null,zero_mul,setIntegral_zero_measure τ ((measureReal_eq_zero_iff).1 null)]
  · dsimp [groupMean]
    field_simp [null]

/-- The group residual is orthogonal to every function of group membership. -/
theorem groupOrthogonal (τ : Z → ℝ) (hτ : Integrable τ μ) (mg : ∀ k, MeasurableSet (cell g k))
    (a : G → ℝ) :
    (∫ z, (τ z-groupMean μ g τ (g z))*a (g z) ∂μ) = 0 := by
  rw [cellIntegral μ g (fun k z => (τ z-groupMean μ g τ k)*a k) mg
    (fun k => (hτ.sub (integrable_const _)).mul_const _)]
  apply sum_eq_zero
  intro k _
  rw [integral_mul_const, integral_sub hτ.integrableOn (integrable_const _),setIntegral_const]
  simp [smul_eq_mul,groupMean_mass]

/-- Squared loss plus the fitted second moment equals the CATE second moment.
Consequently the ranking is the same under centered or uncentered R-squared
whenever its chosen denominator is positive and held fixed across proxies. -/
theorem groupLoss (τ : Z → ℝ) (hτ : MemLp τ 2 μ) (mg : ∀ k, MeasurableSet (cell g k)) :
    (∫ z, (τ z-groupMean μ g τ (g z))^2 ∂μ) + groupCriterion μ g τ = ∫ z, (τ z)^2 ∂μ := by
  have iτ := hτ.integrable one_le_two
  rw [cellIntegral μ g (fun k z => (τ z-groupMean μ g τ k)^2) mg
    (fun k => (hτ.sub (memLp_const _)).integrable_sq), groupCriterion, ← sum_add_distrib]
  rw [cellIntegral μ g (fun _ z => (τ z)^2) mg (fun _ => hτ.integrable_sq)]
  apply sum_congr rfl
  intro k _
  let a := groupMean μ g τ k
  have mean := groupMean_mass μ g τ k
  change μ.real (cell g k) * a = ∫ z in cell g k, τ z ∂μ at mean
  have exp z : (τ z-a)^2 = (τ z)^2-τ z*(2*a)+a^2 := by ring
  change (∫ z in cell g k, (τ z-a)^2 ∂μ) + μ.real (cell g k)*a^2 = _
  simp_rw [exp]
  have delta : IntegrableOn (fun z => τ z^2 - τ z*(2*a)) (cell g k) μ :=
    hτ.integrable_sq.integrableOn.sub (iτ.integrableOn.mul_const _)
  rw [integral_add delta (integrable_const (a^2)),
    integral_sub hτ.integrable_sq.integrableOn (iτ.integrableOn.mul_const (2*a)),
    integral_mul_const,setIntegral_const,← mean,smul_eq_mul]
  ring

/-- A common positive denominator gives the same strict ordering for both
explained second moments and the corresponding population R-squared values. -/
theorem groupR2_rank {H : Type*} [Fintype H] (j : Z → H) (τ : Z → ℝ) (hτ : MemLp τ 2 μ)
    (mg : ∀ k, MeasurableSet (cell g k))
    (mj : ∀ k, MeasurableSet (cell j k))
    {D : ℝ} (hD : 0 < D) :
    groupCriterion μ g τ < groupCriterion μ j τ ↔
       1-(∫ z, (τ z-groupMean μ g τ (g z))^2 ∂μ)/D <
       1-(∫ z, (τ z-groupMean μ j τ (j z))^2 ∂μ)/D := by
  have hg := groupLoss μ g τ hτ mg
  have hj := groupLoss μ j τ hτ mj
  rw [sub_lt_sub_iff_left,div_lt_div_iff_of_pos_right hD]
  constructor <;> intro h <;> linarith
end Groups
end
end GenericML.ModelSelection
