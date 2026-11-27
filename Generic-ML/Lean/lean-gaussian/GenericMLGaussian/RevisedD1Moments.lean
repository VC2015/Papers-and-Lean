import GenericMLGaussian.PaperD1Split
import Mathlib.Probability.Kernel.CondDistrib

/-! The regular one-observation law in Appendix D.  The second moment of the
score is integrated after forming the residual. This matters when fourth
moments of the raw response or regressors need not exist. -/
open Filter Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace GenericML.RevisedD1
open GaussianOLS GaussianOLSMoments MatrixStudentization
noncomputable section
variable {d : ℕ}

def residual (b : Fin d → ℝ) (w : Obs d) : ℝ := w.1 - w.2 ⬝ᵥ b

@[fun_prop] theorem residual_continuous (b : Fin d → ℝ) : Continuous (residual b) :=
  continuous_fst.sub (continuous_snd.dotProduct continuous_const)

@[fun_prop] theorem score_continuous (b : Fin d → ℝ) : Continuous (rawScore b) :=
  (PiLp.continuous_toLp 2 _).comp ((residual_continuous b).smul continuous_snd)

def rowGram (w : Obs d) : Mat d := vecMulVec w.2 w.2

@[fun_prop] theorem rowGram_continuous : Continuous (@rowGram d) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_apply i).comp continuous_snd).mul ((continuous_apply j).comp continuous_snd)

def populationPair (P : Measure (Obs d)) (b : Fin d → ℝ) : Mat d × Mat d :=
  (second P obsVector, second P (rawScore b))

/-- A finite cubic conditional moment is expressed as a nonnegative integral
against the conditional residual law given the regressor. This also asserts its
existence, since the bound is finite. -/
structure RegularLaw (d : ℕ) (c C : ℝ) where
  law : Measure (Obs d)
  prob : IsProbabilityMeasure law
  beta : Fin d → ℝ
  normal : (∫ w, rawScore beta w ∂law) = 0
  xMoment : (∫⁻ w, ENNReal.ofReal (‖obsVector w‖^3) ∂law) ≤ ENNReal.ofReal C
  errorMoment : ∀ᵐ x ∂law.map obsVector,
    (∫⁻ e : ℝ, ENNReal.ofReal (|e|^3) ∂condDistrib (residual beta) obsVector law x) ≤
      ENNReal.ofReal C
  gramLower : lowerForm (populationPair law beta).1 c
  meatLower : lowerForm (populationPair law beta).2 c

attribute [instance] RegularLaw.prob

theorem integral_of_lintegral_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (mf : Measurable f) (nf : ∀ w, 0 ≤ f w)
    {B : ℝ} (hB : 0 ≤ B) (hf : (∫⁻ w, ENNReal.ofReal (f w) ∂P) ≤ ENNReal.ofReal B) :
    Integrable f P ∧ (∫ w, f w ∂P) ≤ B := by
  have i : Integrable f P := ⟨mf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall nf)).2 (hf.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall nf)] at hf
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hf

theorem residualThirdMoment (P : Measure (Obs d)) [IsProbabilityMeasure P] (beta : Fin d → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (xMoment : (∫⁻ w, ENNReal.ofReal (‖obsVector w‖^3) ∂P) ≤ ENNReal.ofReal C)
    (errorMoment : ∀ᵐ x ∂P.map obsVector, (∫⁻ e : ℝ, ENNReal.ofReal (|e|^3)
      ∂condDistrib (residual beta) obsVector P x) ≤ ENNReal.ofReal C) :
    Integrable (fun w => ‖rawScore beta w‖^3) P ∧
    (∫ w, ‖rawScore beta w‖^3 ∂P) ≤ C*C := by
  let X := @obsVector d
  let e := residual beta
  let a := fun x : Eucl d => ENNReal.ofReal (‖x‖^3)
  let b := fun u : ℝ => ENNReal.ofReal (|u|^3)
  have mX : Measurable X := obsVector_continuous.measurable
  have me : Measurable e := (residual_continuous _).measurable
  have ma : Measurable a := by fun_prop
  have mb : Measurable b := by fun_prop
  have mf : Measurable (fun p : Eucl d × ℝ => a p.1 * b p.2) :=
    (ma.comp measurable_fst).mul (mb.comp measurable_snd)
  have block : ∀ w, ENNReal.ofReal (‖rawScore beta w‖^3) = a (X w)*b (e w) := by
    intro w
    change ENNReal.ofReal (‖(WithLp.toLp 2 ((e w) • w.2) : Eucl d)‖^3) = _
    rw [WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_comm]
    exact ENNReal.ofReal_mul (by positivity)
  apply integral_of_lintegral_bound (by fun_prop) (fun _ => by positivity) (mul_nonneg hC hC)
  simp_rw [block]
  have hmap := lintegral_map mf (mX.prodMk me) (μ:=P)
  change (∫⁻ w, a (X w)*b (e w) ∂P) ≤ _
  rw [← hmap, ← compProd_map_condDistrib me.aemeasurable, Measure.lintegral_compProd mf]
  simp_rw [lintegral_const_mul _ mb]
  have hx : (∫⁻ x, a x ∂P.map X) ≤ ENNReal.ofReal C := by
    rw [lintegral_map ma mX]; exact xMoment
  calc
    _ ≤ ∫⁻ x, a x * ENNReal.ofReal C ∂P.map X :=
      lintegral_mono_ae (errorMoment.mono fun x h => by gcongr)
    _ = (∫⁻ x, a x ∂P.map X) * ENNReal.ofReal C := lintegral_mul_const _ ma
    _ ≤ _ := by rw [ENNReal.ofReal_mul hC]; gcongr

theorem scoreMoment {c C : ℝ} (r : RegularLaw d c C) (hC : 0 ≤ C) :
    Integrable (fun w => ‖rawScore r.beta w‖^3) r.law ∧
    (∫ w, ‖rawScore r.beta w‖^3 ∂r.law) ≤ C*C :=
  residualThirdMoment _ _ hC r.xMoment r.errorMoment

theorem rowGram_action (w : Obs d) (v : Eucl d) :
    toEuclideanCLM (𝕜:=ℝ) (rowGram w) v = (w.2 ⬝ᵥ WithLp.ofLp v) • obsVector w := by
  ext i
  change ((vecMulVec w.2 w.2) *ᵥ WithLp.ofLp v) i = _
  rw [vecMulVec_mulVec]
  change w.2 i * _ = _ * w.2 i
  exact mul_comm _ _

theorem rowGram_op (w : Obs d) : ‖toEuclideanCLM (𝕜:=ℝ) (rowGram w)‖ ≤ ‖obsVector w‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro v
  rw [rowGram_action,norm_smul,Real.norm_eq_abs]
  have h : |w.2 ⬝ᵥ WithLp.ofLp v| ≤ ‖v‖*‖obsVector w‖ := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,obsVector,WithLp.ofLp_toLp] using
      (abs_real_inner_le_norm v (obsVector w))
  nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (obsVector w))]

theorem gramOp_continuous : Continuous (fun w : Obs d => ‖toEuclideanCLM (𝕜:=ℝ) (rowGram w)‖) := by
  have h : Continuous (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)) :=
    (toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (h.comp rowGram_continuous).norm

theorem gramMoment {c C : ℝ} (r : RegularLaw d c C) (hC : 0 ≤ C) :
    Integrable (fun w => ‖toEuclideanCLM (𝕜:=ℝ) (rowGram w)‖ ^ (3/2:ℝ)) r.law ∧
    (∫ w, ‖toEuclideanCLM (𝕜:=ℝ) (rowGram w)‖ ^ (3/2:ℝ) ∂r.law) ≤ C := by
  have hx := integral_of_lintegral_bound (by fun_prop) (fun _ => by positivity) hC r.xMoment
  have bound (w : Obs d) : ‖toEuclideanCLM (𝕜:=ℝ) (rowGram w)‖ ^ (3/2:ℝ) ≤ ‖obsVector w‖^3 := by
    calc
      _ ≤ (‖obsVector w‖^2)^(3/2:ℝ) := Real.rpow_le_rpow (norm_nonneg _) (rowGram_op w) (by norm_num)
      _ = _ := by rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have i := hx.1.mono' ((gramOp_continuous.measurable.pow_const (3/2:ℝ)).aestronglyMeasurable)
    (.of_forall fun w => by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using bound w)
  exact ⟨i, (integral_mono i hx.1 bound).trans hx.2⟩

theorem scoreMemLp {c C : ℝ} (r : RegularLaw d c C) (hC : 0 ≤ C) :
    MemLp (rawScore r.beta) 3 r.law := by
  apply (integrable_norm_rpow_iff (score_continuous _).aestronglyMeasurable (by norm_num) (by norm_num)).1
  simpa using (scoreMoment r hC).1

/-- Integration of the residual score commutes with the finite normal
equations whenever the score and the Gram entries are integrable. -/
theorem populationNormalEquation (P : Measure (Obs d)) [IsProbabilityMeasure P]
    (b : Fin d → ℝ) (ix2 : Integrable (fun w : Obs d => ‖obsVector w‖^2) P)
    (iu : Integrable (rawScore b) P) :
    WithLp.ofLp (∫ w, rawScore b w ∂P) = cross (population P) - gram (population P) *ᵥ b := by
  have ix (i j : Fin d) : Integrable (fun w : Obs d => w.2 i*w.2 j) P := by
    apply ix2.mono' ((continuous_apply i).comp continuous_snd |>.mul
      ((continuous_apply j).comp continuous_snd)).aestronglyMeasurable
    apply ae_of_all
    intro w
    change ‖w.2 i*w.2 j‖ ≤ ‖obsVector w‖^2
    rw [norm_mul,sq]
    exact mul_le_mul (PiLp.norm_apply_le (obsVector w) i) (PiLp.norm_apply_le (obsVector w) j)
      (norm_nonneg _) (norm_nonneg _)
  ext i
  rw [eval_integral_piLp (fun j => iu.eval_piLp j), Pi.sub_apply, eq_sub_iff_add_eq]
  rw [population_formula_cross]
  have parts (w : Obs d) : w.2 i*w.1 = (rawScore b w) i + ∑ j, (w.2 i*w.2 j)*b j := by
    change _ = (w.1 - w.2 ⬝ᵥ b) * w.2 i + _
    simp only [dotProduct,sub_mul,Finset.sum_mul]
    ring_nf
  simp_rw [parts]
  rw [integral_add (iu.eval_piLp i) (integrable_finsetSum _ (fun j _ => (ix i j).mul_const _)),
    integral_finsetSum _ (fun j _ => (ix i j).mul_const _)]
  simp_rw [integral_mul_const]
  simp [mulVec,dotProduct,population_formula_gram]

private theorem gram_regular (P : Measure (Obs d)) [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0<c) (ix2 : Integrable (fun w : Obs d => ‖obsVector w‖^2) P)
    (low : lowerForm (second P obsVector) c) :
    (gram (population P)).det ≠ 0 := by
  have good := secondMatrixConditioned P obsVector
    (fun i => (PiLp.continuous_apply (p:=2) (β:=fun _ : Fin d => ℝ) i).comp_aestronglyMeasurable
      obsVector_continuous.aestronglyMeasurable) ix2 le_rfl low
  have h : (second P obsVector).det ≠ 0 := (posDef_of_conditioned hc good).det_pos.ne'
  have eqQ : second P obsVector = gram (population P) := by
    ext i j
    exact (population_formula_gram P i j).symm
  rwa [eqQ] at h

theorem projection_coefficient {c C : ℝ} (r : RegularLaw d c C) (hc : 0 < c) (hC : 0 ≤ C) :
    r.beta = fit (population r.law) := by
  have ix3 := (integral_of_lintegral_bound (by fun_prop) (fun _ => by positivity) hC r.xMoment).1
  have ix2 := integrable_norm_pow_of_le obsVector_continuous.aestronglyMeasurable
    (by norm_num : 2 ≤ 3) ix3
  let Q := gram (population r.law)
  have inv : Q.det ≠ 0 := gram_regular r.law hc ix2 r.gramLower
  have idn := populationNormalEquation r.law r.beta ix2 ((scoreMemLp r hC).integrable (by norm_num))
  rw [r.normal,WithLp.ofLp_zero] at idn
  have qb : cross (population r.law) = Q *ᵥ r.beta := sub_eq_zero.mp idn.symm
  change _ = Q⁻¹ *ᵥ cross (population r.law)
  rw [qb, mulVec_mulVec, nonsing_inv_mul _ inv.isUnit, one_mulVec]

/-- Construct the regular law using exactly the paper's definition
β = Q⁻¹ E[XY]. Its zero population score follows from the normal equations. -/
def fromProjection (P : Measure (Obs d)) [IsProbabilityMeasure P] {c C : ℝ} (hc : 0<c) (hC : 0≤C)
    (xMoment : (∫⁻ w, ENNReal.ofReal (‖obsVector w‖^3) ∂P) ≤ ENNReal.ofReal C)
    (errorMoment : ∀ᵐ x ∂P.map obsVector, (∫⁻ e : ℝ, ENNReal.ofReal (|e|^3)
      ∂condDistrib (residual (fit (population P))) obsVector P x) ≤ ENNReal.ofReal C)
    (gramLower : lowerForm (populationPair P (fit (population P))).1 c)
    (meatLower : lowerForm (populationPair P (fit (population P))).2 c) : RegularLaw d c C where
  law := P
  prob := inferInstance
  beta := fit (population P)
  xMoment := xMoment
  errorMoment := errorMoment
  gramLower := gramLower
  meatLower := meatLower
  normal := by
    let m := population P
    have xs := (integral_of_lintegral_bound (by fun_prop) (fun _ => by positivity) hC xMoment).1
    have xu := integrable_norm_pow_of_le obsVector_continuous.aestronglyMeasurable (by norm_num : 2≤3) xs
    have ui : MemLp (rawScore (fit m)) 3 P := by
      apply (integrable_norm_rpow_iff (score_continuous _).aestronglyMeasurable (by norm_num) (by norm_num)).1
      simpa using (residualThirdMoment P (fit m) hC xMoment errorMoment).1
    have z := populationNormalEquation P (fit m) xu (ui.integrable (by norm_num))
    have inv := gram_regular P hc xu gramLower
    change WithLp.ofLp _ = cross m - gram m *ᵥ ((gram m)⁻¹ *ᵥ cross m) at z
    rw [mulVec_mulVec,mul_nonsing_inv _ inv.isUnit,one_mulVec,sub_self] at z
    exact congrArg (WithLp.toLp 2) z

end
end GenericML.RevisedD1
