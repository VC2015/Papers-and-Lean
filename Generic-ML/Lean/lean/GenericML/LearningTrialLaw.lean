import GenericML.LearningTrial
import GenericML.ArmIntegrals

/-! Realization of the learning experiment under the randomized observation law.
A bounded representative lets the regression class use an everywhere envelope
when the outcome bound in the experiment holds only almost surely. -/
open MeasureTheory ProbabilityTheory GenericML.Population Set
open scoped ENNReal
namespace GenericML.Learning.Causal
noncomputable section
variable {Z : Type*} [MeasurableSpace Z]

private def boundedY (K y : ℝ) := max (-K) (min K y)
private theorem mboundedY (K : ℝ) : Measurable (boundedY K) := measurable_const.max (measurable_const.min measurable_id)
private theorem envelope {K : ℝ} (hK : 0≤K) (y : ℝ) : |boundedY K y|≤K :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private theorem boundedY_of_abs {K y : ℝ} (h : |y|≤K) : boundedY K y=y := by
  rcases abs_le.mp h with ⟨l,u⟩
  simp [boundedY,min_eq_right u,max_eq_right l]

private def M (K : ℝ) (κ : Kernel Z ℝ) (z : Z) := ∫ y,boundedY K y ∂κ z
private def V (K : ℝ) (κ : Kernel Z ℝ) (z : Z) := variance (boundedY K) (κ z)

private theorem lp (κ : Kernel Z ℝ) [IsMarkovKernel κ] {K : ℝ} (hK : 0≤K) (z : Z) :
    MemLp (boundedY K) 2 (κ z) :=
  MemLp.of_bound (mboundedY K).aestronglyMeasurable K (.of_forall (envelope hK))

private theorem armFacts (κ : Kernel Z ℝ) [IsMarkovKernel κ] {K : ℝ} (hK : 0≤K) :
    Measurable (M K κ) ∧ Measurable (V K κ) ∧ (∀ z, |M K κ z| ≤ K) ∧ (∀ z, |V K κ z| ≤ K^2) := by
  have m : Measurable (M K κ) := (mboundedY K).stronglyMeasurable.integral_kernel.measurable
  have second : Measurable (fun z => ∫ y,(boundedY K y)^2 ∂κ z) :=
    ((mboundedY K).pow_const 2).stronglyMeasurable.integral_kernel.measurable
  have v (z : Z) : V K κ z = (∫ y,(boundedY K y)^2 ∂κ z) - (M K κ z)^2 := variance_def' (lp κ hK z)
  refine ⟨m,by simp only [funext v]; exact second.sub (m.pow_const 2),?_,?_⟩
  · intro z
    simpa [M] using norm_integral_le_of_norm_le_const (μ:=κ z) (f:=boundedY K) (.of_forall (envelope hK))
  · intro z
    have bs := norm_integral_le_of_norm_le_const (μ:=κ z) (f:=fun y => (boundedY K y)^2) (C:=K^2)
      (.of_forall (fun y => by simpa [Real.norm_eq_abs,abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (envelope hK y) 2))
    have m2 : (∫ y,(boundedY K y)^2 ∂κ z) ≤ K^2 := (le_abs_self _).trans (by simpa using bs)
    have pos : 0 ≤ V K κ z := variance_nonneg _ _
    rw [abs_of_nonneg pos,v]
    linarith [sq_nonneg (M K κ z)]

private theorem armPolynomial (κ : Kernel Z ℝ) [IsMarkovKernel κ] {K : ℝ} (hK : 0≤K) (z : Z)
    (a b c : ℝ) :
    (∫ y,a+b*boundedY K y+c*(boundedY K y)^2 ∂κ z) = a+b*M K κ z+c*((M K κ z)^2+V K κ z) := by
  have h := lp κ hK z
  have i1 := (h.integrable one_le_two).const_mul b
  have i2 := h.integrable_sq.const_mul c
  have plus : Integrable (fun y => a+b*boundedY K y) (κ z) := (integrable_const a).add i1
  rw [integral_add plus i2,integral_add (integrable_const a) i1, integral_const_mul,integral_const_mul]
  simp only [V,variance_def' h,Pi.pow_apply,M,integral_const,measureReal_univ_eq_one,one_smul]
  ring

private theorem coeffMeas (a : Bool → Z → ℝ) (ma : ∀ d,Measurable (a d)) :
    Measurable (fun x : Z × ArmObservation => a x.2.1 x.1) := by
  have h : (fun x : Z × ArmObservation => a x.2.1 x.1) =
      (fun x : Z × ArmObservation => if x.2.1=true then a true x.1 else a false x.1) := by
    funext x; cases x.2.1 <;> simp
  rw [h]
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    ((ma true).comp measurable_fst) ((ma false).comp measurable_fst)

/-- The conditional quadratic expectation follows by integrating separately in
the two randomized arms. The coefficient functions may depend on covariates. -/
theorem experimentQuadratic (E : Experiment Z) {K : ℝ} (hK : 0≤K)
    (a b c : Bool → Z → ℝ)
    (hm : ∀ d,Measurable (a d) ∧ Measurable (b d) ∧ Measurable (c d))
    (hb : ∃ L : ℝ,∀ d z, |a d z|≤L ∧ |b d z|≤L ∧ |c d z|≤L) :
    (∫ x : Z × ArmObservation, a x.2.1 x.1 + b x.2.1 x.1 * boundedY K x.2.2 +
       c x.2.1 x.1 * (boundedY K x.2.2)^2 ∂E.joint) =
      ∫ z, quadraticMean (E.p z) (M K E.K₀ z) (M K E.K₁ z) (V K E.K₀ z) (V K E.K₁ z)
        (fun d => a d z) (fun d => b d z) (fun d => c d z) ∂E.μ := by
  let F (x : Z × ArmObservation) := a x.2.1 x.1+b x.2.1 x.1*boundedY K x.2.2+c x.2.1 x.1*(boundedY K x.2.2)^2
  have my : Measurable (fun x : Z × ArmObservation => boundedY K x.2.2) := (mboundedY K).comp (measurable_snd.comp measurable_snd)
  have mF : Measurable F := ((coeffMeas a (fun d => (hm d).1)).add
    ((coeffMeas b (fun d => (hm d).2.1)).mul my)).add ((coeffMeas c (fun d => (hm d).2.2)).mul (my.pow_const 2))
  obtain ⟨L,bL⟩:=hb
  have iF : Integrable F (E.μ ⊗ₘ E.kernel) := by
    apply (integrable_const (L+L*K+L*K^2)).mono' mF.aestronglyMeasurable
    filter_upwards with x
    obtain ⟨ha,hb,hc⟩:=bL x.2.1 x.1
    have hL := (abs_nonneg _).trans ha
    have h1 := mul_le_mul hb (envelope hK x.2.2) (abs_nonneg _) hL
    have h2 := mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) (envelope hK x.2.2) 2) (sq_nonneg _) hL
    change |(_+_)+_| ≤ _
    apply (abs_add_le _ _).trans
    apply add_le_add ((abs_add_le _ _).trans (add_le_add ha (by simpa [abs_mul] using h1)))
    simpa only [abs_mul,abs_pow] using h2
  change (∫ x,F x ∂(E.μ ⊗ₘ E.kernel))=_
  rw [Measure.integral_compProd iF]
  apply integral_congr_ae
  filter_upwards [(Measure.integrable_compProd_iff iF.aestronglyMeasurable).mp iF |>.1] with z iz
  let G := fun t : ArmObservation => F (z,t)
  change Integrable G (_+_) at iz
  have both := integrable_add_measure.mp iz
  change (∫ t, G t ∂(_+_))=_
  rw [integral_add_measure both.1 both.2]
  simp only [integral_smul_measure,(measurableEmbedding_prodMk_left true).integral_map,
    (measurableEmbedding_prodMk_left false).integral_map,ENNReal.toReal_ofReal (E.overlap z).1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (E.overlap z).2.le),smul_eq_mul,G,F]
  rw [armPolynomial E.K₁ hK,armPolynomial E.K₀ hK]
  exact add_comm _ _

/-- A bounded representative of the actual experiment supplies all primitives
for the convex learning result. Its design and joint law are those of E. -/
def experimentTrial (E : Experiment Z) {K : ℝ} (hK : 1≤K) (bw : ∀ z,w (E.p z)≤K) :
    Trial (Z × ArmObservation) Z E.joint E.μ K where
  z := Prod.fst
  arm x := x.2.1
  y x := boundedY K x.2.2
  p := E.p
  m0 := M K E.K₀
  m1 := M K E.K₁
  v0 := V K E.K₀
  v1 := V K E.K₁
  mz := measurable_fst
  md := measurable_fst.comp measurable_snd
  my := (mboundedY K).comp (measurable_snd.comp measurable_snd)
  mp := E.measurable_p
  mm0 := (armFacts E.K₀ (zero_le_one.trans hK)).1
  mm1 := (armFacts E.K₁ (zero_le_one.trans hK)).1
  mv0 := (armFacts E.K₀ (zero_le_one.trans hK)).2.1
  mv1 := (armFacts E.K₁ (zero_le_one.trans hK)).2.1
  hK := hK
  byBound x := envelope (zero_le_one.trans hK) x.2.2
  overlap := E.overlap
  bw := bw
  bm0 := (armFacts E.K₀ (zero_le_one.trans hK)).2.2.1
  bm1 := (armFacts E.K₁ (zero_le_one.trans hK)).2.2.1
  bv0 := (armFacts E.K₀ (zero_le_one.trans hK)).2.2.2
  bv1 := (armFacts E.K₁ (zero_le_one.trans hK)).2.2.2
  moments := experimentQuadratic E (zero_le_one.trans hK)

/-- Under the observed-outcome envelope, the trial has the original response,
the original conditional means and the original conditional variances almost
surely. Strict overlap makes the joint envelope valid in both arms. -/
theorem experimentTrial_agrees (E : Experiment Z) {K : ℝ} (hK : 1≤K) (bw : ∀ z,w (E.p z)≤K)
    (byObs : ∀ᵐ x ∂E.joint, |Experiment.outcome x|≤K) :
    let T := experimentTrial E hK bw
    T.y =ᵐ[E.joint] Experiment.outcome ∧ T.m0 =ᵐ[E.μ] E.mean₀ ∧ T.m1 =ᵐ[E.μ] E.mean₁ ∧
      T.v0 =ᵐ[E.μ] E.var₀ ∧ T.v1 =ᵐ[E.μ] E.var₁ := by
  have one (κ : Kernel Z ℝ) [IsMarkovKernel κ] (z : Z) (h : ∀ᵐ y ∂κ z, |y|≤K) :
      M K κ z = meanY (κ z) ∧ V K κ z = variance id (κ z) := by
    have eq : boundedY K =ᵐ[κ z] id := h.mono (fun _ hy => boundedY_of_abs hy)
    have hc := lp κ (zero_le_one.trans hK) z
    have hi : MemLp (id : ℝ→ℝ) 2 (κ z) := hc.ae_eq eq
    have eqM := integral_congr_ae eq
    refine ⟨eqM,?_⟩
    unfold V
    simp only [variance_def' hc,variance_def' hi,Pi.pow_apply,eqM]
    rw [integral_congr_ae (eq.pow_const 2)]
  have h : ∀ᵐ z ∂E.μ, (∀ᵐ y ∂E.K₀ z, |y| ≤ K) ∧ (∀ᵐ y ∂E.K₁ z, |y| ≤ K) := by
    change ∀ᵐ x ∂(E.μ ⊗ₘ E.kernel), |x.2.2|≤K at byObs
    filter_upwards [Measure.ae_ae_of_ae_compProd byObs] with z hz
    change ∀ᵐ w : ArmObservation ∂(ENNReal.ofReal (E.p z) • (E.K₁ z).map (Prod.mk true) +
      ENNReal.ofReal (1 - E.p z) • (E.K₀ z).map (Prod.mk false)), |w.2|≤K at hz
    obtain ⟨ht,hf⟩:=ae_add_measure_iff.mp hz
    exact ⟨ae_of_ae_map measurable_prodMk_left.aemeasurable ((Measure.ae_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (E.overlap z).2))).mp hf),
      ae_of_ae_map measurable_prodMk_left.aemeasurable ((Measure.ae_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (E.overlap z).1)).mp ht)⟩
  exact ⟨byObs.mono (fun _ hx => boundedY_of_abs hx),
    h.mono (fun z hx => (one E.K₀ z hx.1).1),h.mono (fun z hx => (one E.K₁ z hx.2).1),
    h.mono (fun z hx => (one E.K₀ z hx.1).2),h.mono (fun z hx => (one E.K₁ z hx.2).2)⟩

/-- The observable quadratic identity is stated in the original outcome and
conditional moments of the randomized experiment, including its null sets. -/
theorem observedQuadratic (E : Experiment Z) {K : ℝ} (hK : 1≤K) (bw : ∀ z,w (E.p z)≤K)
    (byObs : ∀ᵐ x ∂E.joint, |Experiment.outcome x|≤K) (a b c : Bool → Z → ℝ)
    (hm : ∀ d,Measurable (a d) ∧ Measurable (b d) ∧ Measurable (c d))
    (hb : ∃ L : ℝ,∀ d z, |a d z|≤L ∧ |b d z|≤L ∧ |c d z|≤L) :
    (∫ x : Z × ArmObservation, a x.2.1 x.1+b x.2.1 x.1*x.2.2+c x.2.1 x.1*x.2.2^2 ∂E.joint) =
      ∫ z,quadraticMean (E.p z) (E.mean₀ z) (E.mean₁ z) (E.var₀ z) (E.var₁ z)
        (fun d => a d z) (fun d => b d z) (fun d => c d z) ∂E.μ := by
  let T := experimentTrial E hK bw
  obtain ⟨hy,hm0,hm1,hv0,hv1⟩:=experimentTrial_agrees E hK bw byObs
  calc
    _ = ∫ x, a (T.arm x) (T.z x)+b (T.arm x) (T.z x)*T.y x+c (T.arm x) (T.z x)*(T.y x)^2 ∂E.joint := by
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      change _ = a x.2.1 x.1+b x.2.1 x.1*T.y x+c x.2.1 x.1*(T.y x)^2
      rw [show T.y x=x.2.2 from hx]
    _ = _ := T.moments a b c hm hb
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hm0,hm1,hv0,hv1] with z h0 h1 j0 j1
      change quadraticMean (E.p z) (T.m0 z) (T.m1 z) (T.v0 z) (T.v1 z) _ _ _ = _
      rw [show T.m0 z=E.mean₀ z from h0,show T.m1 z=E.mean₁ z from h1,
        show T.v0 z=E.var₀ z from j0,show T.v1 z=E.var₁ z from j1]

end
end GenericML.Learning.Causal
