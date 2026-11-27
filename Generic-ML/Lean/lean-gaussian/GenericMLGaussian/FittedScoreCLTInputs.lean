import GenericMLGaussian.FittedScore
import GenericMLGaussian.PrimitiveScore
import GenericMLGaussian.ScoreCovariance

/-! The fitted residual score has the exact isotropy and Lyapunov moments
used by the triangular-array CLT, uniformly over the paper's population class. -/
open MeasureTheory Matrix Finset InnerProductSpace ProbabilityTheory
open scoped RealInnerProductSpace MatrixOrder
namespace GenericML.GaussianOLS
open GaussianOLSMoments MatrixStudentization GaussianOLSScoreMoment
noncomputable section
variable {d : ℕ}

def obsVector (w : Obs d) : Eucl d := WithLp.toLp 2 w.2
@[fun_prop] theorem obsVector_continuous : Continuous (@obsVector d) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp continuous_snd

def fittedRaw (b : Fin d → ℝ) (w : Obs d) : Eucl d :=
  WithLp.toLp 2 ((w.1-dotProduct w.2 b) • w.2)

theorem euclidPrimitiveWeight (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ C : ℝ}
    (hδ : 0<δ) (iy : Integrable (fun w : Obs d => |w.1|^((4:ℝ)+δ)) P)
    (ix : Integrable (fun w => ‖obsVector w‖^((4:ℝ)+δ)) P)
    (mom : (∫ w : Obs d, |w.1|^((4:ℝ)+δ) ∂P) + (∫ w, ‖obsVector w‖^((4:ℝ)+δ) ∂P) ≤ C) :
    Integrable (weight δ) P ∧ (∫ w,weight δ w ∂P) ≤ C := by
  have bound (w : Obs d) : weight δ w ≤ |w.1|^(4+δ) + ‖obsVector w‖^(4+δ) := by
    have hx : ‖w.2‖ ≤ ‖obsVector w‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => PiLp.norm_apply_le (obsVector w) i
    exact add_le_add_right (Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)) _
  have mw : Measurable (weight δ (d:=d)) := by unfold weight; fun_prop
  have iw : Integrable (weight δ) P := (iy.add ix).mono' mw.aestronglyMeasurable
    (.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg]
      · exact bound w
      · unfold weight; positivity)
  obtain h := integral_mono iw (iy.add ix) bound
  simp only [Pi.add_apply] at h
  rw [integral_add iy ix] at h
  exact ⟨iw,h.trans mom⟩

/-- The same fitted raw score enters the OLS estimating equation, the
residual-based sandwich, and the probability law of the CLT. -/
theorem fittedScoreIdentities (P : Measure (Obs d)) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0<δ) (iw : Integrable (weight δ) P) :
    let m := population P
    second P obsVector = gram m ∧
    residualScore P Prod.fst obsVector = fittedRaw (fit m) ∧
    second P (fittedRaw (fit m)) = (estimatedPair m).2 := by
  let m := population P
  have gramEq : second P obsVector = gram m := by
    ext i j
    exact (population_formula_gram P i j).symm
  refine ⟨gramEq,?_,?_⟩
  · funext w
    change (w.1-innerSL ℝ (toEuclideanCLM (𝕜:=ℝ) (second P obsVector)⁻¹
      (∫ w : Obs d,w.1 • obsVector w ∂P)) (obsVector w)) • obsVector w = fittedRaw _ w
    rw [gramEq]
    unfold obsVector
    rw [populationCrossVector P hδ iw,toEuclideanCLM_toLp,innerSL_apply_apply,
      EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial]
    rfl
  · ext i j
    exact populationScoreMeat P hδ iw _ i j

private theorem secondPosDef {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Eucl d) {c : ℝ} (hc : 0<c) (low : ∀ v : Fin d → ℝ,
      c*(∑ i,(v i)^2) ≤ dotProduct (star v) ((second μ X) *ᵥ v)) : (second μ X).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.IsHermitian.ext ?_, fun v hv => ?_⟩
  · intro i j
    change star (∫ w,X w j*X w i ∂μ) = ∫ w,X w i*X w j ∂μ
    simp [mul_comm]
  · obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by
      by_contra! h
      exact hv (funext h)
    have sqsum := Finset.single_le_sum (f:=fun j => (v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact (mul_pos hc ((sq_pos_of_ne_zero hi).trans_le sqsum)).trans_le (low v)

/-- The constants η and M are independent of the population law.  The random
vector in this conclusion is the one obtained by applying the population
sandwich multiplier to the actual fitted residual. -/
theorem uniformFittedScoreCLTInputs (d : ℕ) {δ η c C : ℝ} (hδ : 0<δ) (hη : 0<η)
    (hηδ : 2*η≤δ) (hc : 0<c) (hC : 0≤C) :
    ∃ M : ℝ, ∀ (P : Measure (Obs d)) [IsProbabilityMeasure P]
      (_ : Integrable (fun w : Obs d => |w.1|^((4:ℝ)+δ)) P)
      (_ : Integrable (fun w => ‖obsVector w‖^((4:ℝ)+δ)) P)
      (_ : (∫ w : Obs d, |w.1|^((4:ℝ)+δ) ∂P) + (∫ w, ‖obsVector w‖^((4:ℝ)+δ) ∂P) ≤ C)
      (_ : ∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤ dotProduct (star v) (gram (population P) *ᵥ v))
      (_ : ∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤ dotProduct (star v) ((estimatedPair (population P)).2 *ᵥ v)),
      let m := population P
      let Z := fun w => toEuclideanCLM (𝕜:=ℝ) (multiplier (estimatedPair m)) (fittedRaw (fit m) w)
      MemLp Z 2 P ∧ (∀ t, (∫ w, ⟪Z w,t⟫_ℝ ∂P)=0) ∧
        (∀ t, (∫ w, ⟪Z w,t⟫_ℝ^2 ∂P)=‖t‖^2) ∧
        Integrable (fun w => ‖Z w‖^((2:ℝ)+η)) P ∧ (∫ w,‖Z w‖^((2:ℝ)+η) ∂P) ≤ M := by
  obtain ⟨M,hm⟩ := uniformPrimitiveScoreMoment d (C:=C) (δ:=δ) (η:=η) (c:=c) hc hC hη.le hηδ
  refine ⟨M,?_⟩
  intro P _ iy ix mom gramlow meatlow
  obtain ⟨iw,bw⟩ := euclidPrimitiveWeight P hδ iy ix mom
  obtain ⟨geq,ueq,jeq⟩ := fittedScoreIdentities P hδ iw
  let m := population P
  let Q := gram m
  let J := (estimatedPair m).2
  let U := fittedRaw (fit m)
  let Z := fun w => toEuclideanCLM (𝕜:=ℝ) (multiplier (Q,J)) (U w)
  have μU : residualScore P Prod.fst obsVector = U := ueq
  have g : second P obsVector = Q := geq
  have j : second P U = J := jeq
  have my := continuous_fst.aestronglyMeasurable (μ:=P)
  have mx := obsVector_continuous.aestronglyMeasurable (μ:=P)
  have mwU := hm P Prod.fst obsVector my mx iy ix mom (by rwa [g]) (by rwa [μU,j])
  have zw : whiteInfluence P Prod.fst obsVector = Z := by
    unfold whiteInfluence
    rw [g,μU,j]
  rw [zw] at mwU
  have qpd : Q.PosDef := g ▸ secondPosDef P obsVector hc (by rwa [g])
  have jpd : J.PosDef := j ▸ secondPosDef P U hc (by rwa [j])
  let B := betaForm P (second P obsVector) Prod.fst obsVector
  have u_meas : AEStronglyMeasurable U P := by
    rw [← μU]
    exact (my.sub (B.continuous.comp_aestronglyMeasurable mx)).smul mx
  have i2 := (standardizedScoreMoment P (ContinuousLinearMap.id ℝ _) B Prod.fst obsVector
    (a:=1) (b:=‖B‖) (η:=0) (δ:=δ) ContinuousLinearMap.norm_id_le le_rfl le_rfl (by linarith)
    my mx iy ix mom).1
  have u2 : MemLp U 2 P := (memLp_two_iff_integrable_sq_norm u_meas).2 (by
    rw [← μU]
    simpa only [residualScore,B,add_zero,Real.rpow_two,standardizedScore,ContinuousLinearMap.id_apply] using i2)
  have j' : scoreSecondMatrix P U = J := j
  have cent (i : Fin d) : (∫ w,U w i ∂P)=0 := populationScoreMean P hδ iw qpd.det_pos.ne' i
  have iso := whitenedScoreCLTInputs P U Q qpd u2 cent (j' ▸ jpd)
  have same (w : Obs d) : sandwichWhiten Q (scoreSecondMatrix P U) (U w) = Z w := by
    rw [j']
    unfold sandwichWhiten Z multiplier sandwich invRoot psdRoot bentkusWhiteningCLM bentkusWhiteningMatrix
    rw [qpd.inv.isHermitian.eq, map_mul]
    rfl
  simp only [same] at iso
  exact ⟨iso.1,iso.2.1,iso.2.2,mwU⟩

end
end GenericML.GaussianOLS
