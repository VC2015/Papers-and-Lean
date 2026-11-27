import GenericML.Oracle
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Variance

/-! Binary randomized treatment with an arbitrary conditional outcome law in
each arm. All observed moments are integrals against the joint observation law. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace GenericML.Population
noncomputable section

abbrev ArmObservation := Bool × ℝ

/-- The conditional law of (D,Y), with treatment probability p and the two
arm-specific conditional distributions of Y. -/
def armMixture (p : ℝ) (ν₀ ν₁ : Measure ℝ) : Measure ArmObservation :=
  ENNReal.ofReal p • ν₁.map (Prod.mk true) +
    ENNReal.ofReal (1-p) • ν₀.map (Prod.mk false)

variable {Z : Type*} [MeasurableSpace Z]

def randomizationKernel (p : Z → ℝ) (hp : Measurable p) (K₀ K₁ : Kernel Z ℝ) :
    Kernel Z ArmObservation where
  toFun z := armMixture (p z) (K₀ z) (K₁ z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [armMixture, Measure.add_apply, Measure.smul_apply,
      Measure.map_apply measurable_prodMk_left hs, smul_eq_mul]
    exact (hp.ennreal_ofReal.mul (K₁.measurable_coe (measurable_prodMk_left hs))).add
      (((measurable_const.sub hp).ennreal_ofReal).mul (K₀.measurable_coe (measurable_prodMk_left hs)))

theorem randomizationMarkov (p : Z → ℝ) (hp : Measurable p) (K₀ K₁ : Kernel Z ℝ)
    [IsMarkovKernel K₀] [IsMarkovKernel K₁] (prob : ∀ z, 0 ≤ p z ∧ p z ≤ 1) :
    IsMarkovKernel (randomizationKernel p hp K₀ K₁) := by
  refine ⟨fun z => ⟨?_⟩⟩
  change armMixture (p z) (K₀ z) (K₁ z) univ = 1
  simp only [armMixture, Measure.add_apply, Measure.smul_apply, Measure.map_apply measurable_prodMk_left
    MeasurableSet.univ, preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (prob z).1 (sub_nonneg.mpr (prob z).2)]
  simp

theorem integral_armMixture {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (ν₀ ν₁ : Measure ℝ)
    (f : ArmObservation → ℝ) (int : Integrable f (armMixture p ν₀ ν₁)) :
    (∫ t, f t ∂armMixture p ν₀ ν₁) =
      p*(∫ y, f (true,y) ∂ν₁) + (1-p)*(∫ y, f (false,y) ∂ν₀) := by
  change Integrable f (_+_) at int
  have both := integrable_add_measure.mp int
  unfold armMixture
  simp only [integral_add_measure both.1 both.2, integral_smul_measure,
    (measurableEmbedding_prodMk_left true).integral_map,
    (measurableEmbedding_prodMk_left false).integral_map,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hq), smul_eq_mul]

def meanY (ν : Measure ℝ) := ∫ y, y ∂ν

private theorem affineMean (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Integrable (id : ℝ → ℝ) ν) (a b : ℝ) :
    (∫ y, a*y+b ∂ν) = a*meanY ν+b := by
  change Integrable (fun y : ℝ => y) ν at h
  rw [integral_add (h.const_mul a) (integrable_const b), integral_const_mul]
  simp [meanY]

private theorem affineSecond (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : MemLp (id : ℝ → ℝ) 2 ν) (a b : ℝ) :
    (∫ y, (a*y+b)^2 ∂ν) = (a*meanY ν+b)^2+a^2*variance (id : ℝ → ℝ) ν := by
  have eq (y : ℝ) : (a*y+b)^2 = a^2*y^2+(2*a*b)*y+b^2 := by ring
  have i2 : Integrable (fun y : ℝ => y^2) ν := h.integrable_sq
  have i1 : Integrable (fun y : ℝ => y) ν := h.integrable one_le_two
  have first : Integrable (fun y : ℝ => a^2*y^2 + (2*a*b)*y) ν :=
    (h.integrable_sq.const_mul _).add ((h.integrable one_le_two).const_mul _)
  have ih (c : ℝ) : (∫ y, c*y ∂ν) = c*(∫ y,y ∂ν) := integral_const_mul c id
  simp only [eq, ih, integral_add first (integrable_const (b^2)),
    integral_add (i2.const_mul (a^2)) (i1.const_mul (2*a*b)),
    integral_const_mul, variance_def' h, Pi.pow_apply, id_eq, meanY, integral_const,
    measureReal_univ_eq_one, one_smul]
  ring

private def residualSlope (m : Method) (p : ℝ) (d : Bool) : ℝ := match m with
  | .wr => 1
  | .ht => if d then 1/p else -1/(1-p)

private def residualOffset (m : Method) (p b f : ℝ) (d : Bool) : ℝ := match m with
  | .wr => -b-((if d then 1 else 0)-p)*f
  | .ht => -(residualSlope .ht p d)*b-f

private def scoreWeight (m : Method) (p v : ℝ) (d : Bool) : ℝ := match m with
  | .wr => ((if d then 1 else 0)-p)*v/(p*(1-p))
  | .ht => v

private def lossWeight (m : Method) (p : ℝ) : ℝ := match m with
  | .wr => 1/(p*(1-p))
  | .ht => 1

/-- Observed-data regression score in the weighted-residual or HT regression. -/
def observedScore (m : Method) (p b f v : ℝ) (w : ArmObservation) :=
  scoreWeight m p v w.1 * (residualSlope m p w.1*w.2+residualOffset m p b f w.1)

/-- Observed squared regression residual, with the weight specified by the chosen loss. -/
def observedLoss (m : Method) (p b f : ℝ) (w : ArmObservation) :=
  lossWeight m p * (residualSlope m p w.1*w.2+residualOffset m p b f w.1)^2

theorem scoreGivenCovariates (m : Method) (p b f v : ℝ) (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hp : 0 < p) (hq : p < 1) (h₀ : Integrable (id : ℝ → ℝ) ν₀)
    (h₁ : Integrable (id : ℝ → ℝ) ν₁)
    (int : Integrable (observedScore m p b f v) (armMixture p ν₀ ν₁)) :
    (∫ t, observedScore m p b f v t ∂armMixture p ν₀ ν₁) =
      armScore m p (meanY ν₀) (meanY ν₁) b f v := by
  rw [integral_armMixture hp.le hq.le _ _ _ int]
  simp only [observedScore, integral_const_mul, affineMean ν₀ h₀, affineMean ν₁ h₁]
  have hn := hp.ne'
  have ht := (sub_pos.mpr hq).ne'
  cases m <;> simp [scoreWeight, residualSlope, residualOffset, armScore] <;> ring

theorem lossGivenCovariates (m : Method) (p b f : ℝ) (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hp : 0 < p) (hq : p < 1) (h₀ : MemLp (id : ℝ → ℝ) 2 ν₀)
    (h₁ : MemLp (id : ℝ → ℝ) 2 ν₁)
    (int : Integrable (observedLoss m p b f) (armMixture p ν₀ ν₁)) :
    (∫ t, observedLoss m p b f t ∂armMixture p ν₀ ν₁) =
      armLoss m p (meanY ν₀) (meanY ν₁) (variance id ν₀) (variance id ν₁) b f := by
  rw [integral_armMixture hp.le hq.le _ _ _ int]
  simp only [observedLoss, integral_const_mul, affineSecond ν₀ h₀, affineSecond ν₁ h₁]
  have hn := hp.ne'
  have ht := (sub_pos.mpr hq).ne'
  cases m <;> simp only [lossWeight, residualSlope, residualOffset, armLoss, Bool.false_eq_true, if_true, if_false, ↓reduceIte] <;> field_simp [hn,ht] <;> ring

/-- A randomized trial specified by its covariate law, propensity and arbitrary
conditional laws of the two potential outcomes. Only the selected marginal is
used; no assumption on the dependence of the potential outcomes is needed. -/
structure Experiment (Z : Type*) [MeasurableSpace Z] where
  μ : Measure Z
  probability : IsProbabilityMeasure μ
  p : Z → ℝ
  measurable_p : Measurable p
  overlap : ∀ z, 0 < p z ∧ p z < 1
  K₀ : Kernel Z ℝ
  K₁ : Kernel Z ℝ
  markov₀ : IsMarkovKernel K₀
  markov₁ : IsMarkovKernel K₁

attribute [instance] Experiment.probability Experiment.markov₀ Experiment.markov₁

namespace Experiment
variable (E : Experiment Z)

def kernel := randomizationKernel E.p E.measurable_p E.K₀ E.K₁

instance : IsMarkovKernel E.kernel :=
  randomizationMarkov _ _ _ _ (fun z => ⟨(E.overlap z).1.le, (E.overlap z).2.le⟩)

def joint : Measure (Z × ArmObservation) := E.μ ⊗ₘ E.kernel

def mean₀ (z : Z) := meanY (E.K₀ z)
def mean₁ (z : Z) := meanY (E.K₁ z)
def var₀ (z : Z) := variance id (E.K₀ z)
def var₁ (z : Z) := variance id (E.K₁ z)
def outcome (t : Z × ArmObservation) : ℝ := t.2.2

/-- Finite second moment of the observed outcome implies both conditional
second moments a.e.; strict overlap permits cancellation of either arm mass. -/
theorem conditionalMoments (hy : MemLp (outcome (Z := Z)) 2 E.joint) :
    ∀ᵐ z ∂E.μ, MemLp (id : ℝ → ℝ) 2 (E.K₀ z) ∧ MemLp (id : ℝ → ℝ) 2 (E.K₁ z) := by
  have hint : Integrable (fun w : Z × ArmObservation => (w.2.2)^2) (E.μ ⊗ₘ E.kernel) :=
    hy.integrable_sq
  have h := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
  filter_upwards [h.1] with z hz
  change Integrable (fun w : ArmObservation => w.2^2) (_ + _) at hz
  have hparts := integrable_add_measure.mp hz
  have cancel (ν : Measure ℝ) (d : Bool) (a : ℝ) (pos : 0<a)
      (hi : Integrable (fun w : ArmObservation => w.2^2)
        (ENNReal.ofReal a • ν.map (Prod.mk d))) : MemLp (id : ℝ → ℝ) 2 ν := by
    apply (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    have hi' := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr pos) ENNReal.ofReal_ne_top).mp hi
    exact (measurableEmbedding_prodMk_left d).integrable_map_iff.mp hi'
  exact ⟨cancel _ false _ (sub_pos.mpr (E.overlap z).2) hparts.2,
    cancel _ true _ (E.overlap z).1 hparts.1⟩

def score (m : Method) (b f v : Z → ℝ) (w : Z × ArmObservation) : ℝ :=
  observedScore m (E.p w.1) (b w.1) (f w.1) (v w.1) w.2

def loss (m : Method) (b f : Z → ℝ) (w : Z × ArmObservation) : ℝ :=
  observedLoss m (E.p w.1) (b w.1) (f w.1) w.2

theorem scoreIntegral (m : Method) (b f v : Z → ℝ)
    (hy : MemLp (outcome (Z := Z)) 2 E.joint) (hs : Integrable (E.score m b f v) E.joint) :
    (∫ w, E.score m b f v w ∂E.joint) =
    ∫ z, armScore m (E.p z) (E.mean₀ z) (E.mean₁ z) (b z) (f z) (v z) ∂E.μ := by
  change Integrable (E.score m b f v) (E.μ ⊗ₘ E.kernel) at hs
  rw [joint, Measure.integral_compProd hs]
  apply integral_congr_ae
  have h := (Measure.integrable_compProd_iff hs.aestronglyMeasurable).mp hs
  filter_upwards [E.conditionalMoments hy, h.1] with z hz hcond
  exact scoreGivenCovariates m (E.p z) (b z) (f z) (v z) (E.K₀ z) (E.K₁ z) (E.overlap z).1 (E.overlap z).2
    (hz.1.integrable one_le_two) (hz.2.integrable one_le_two) hcond

theorem lossIntegral (m : Method) (b f : Z → ℝ)
    (hy : MemLp (outcome (Z := Z)) 2 E.joint) (hs : Integrable (E.loss m b f) E.joint) :
    (∫ w, E.loss m b f w ∂E.joint) =
    ∫ z, armLoss m (E.p z) (E.mean₀ z) (E.mean₁ z) (E.var₀ z) (E.var₁ z) (b z) (f z) ∂E.μ := by
  change Integrable (E.loss m b f) (E.μ ⊗ₘ E.kernel) at hs
  rw [joint, Measure.integral_compProd hs]
  apply integral_congr_ae
  have h := (Measure.integrable_compProd_iff hs.aestronglyMeasurable).mp hs
  filter_upwards [E.conditionalMoments hy, h.1] with z hz hcond
  exact lossGivenCovariates m (E.p z) (b z) (f z) (E.K₀ z) (E.K₁ z) (E.overlap z).1 (E.overlap z).2 hz.1 hz.2 hcond

theorem kernelSecondMoments
    (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    {ε : ℝ} (he : 0<ε) (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) :
    let M := fun (K : Kernel Z ℝ) z => ∫ y, y^2 ∂K z
    Integrable (M E.K₀) E.μ ∧ Integrable (M E.K₁) E.μ := by
  let M := fun (K : Kernel Z ℝ) z => ∫ y, y^2 ∂K z
  let V := fun z => ∫ w : ArmObservation, w.2^2 ∂E.kernel z
  have hint : Integrable (fun w : Z × ArmObservation => w.2.2^2) (E.μ ⊗ₘ E.kernel) := hy.integrable_sq
  have inner := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
  have iV : Integrable V E.μ := by
    have absq (x : ℝ) : |x^2|=x^2 := abs_of_nonneg (sq_nonneg x)
    simpa only [V, Real.norm_eq_abs, absq] using inner.2
  have bound : ∀ᵐ z ∂E.μ, ε*M E.K₀ z ≤ V z ∧ ε*M E.K₁ z ≤ V z := by
    filter_upwards [inner.1] with z iz
    have eval : V z = E.p z * M E.K₁ z + (1-E.p z)*M E.K₀ z :=
      integral_armMixture (E.overlap z).1.le (E.overlap z).2.le _ _ _ iz
    have pos (K : Kernel Z ℝ) : 0 ≤ M K z := integral_nonneg (fun y => sq_nonneg y)
    rw [eval]
    constructor
    · linarith [mul_le_mul_of_nonneg_right (overlap z).2 (pos E.K₀),
        mul_nonneg (E.overlap z).1.le (pos E.K₁)]
    · linarith [mul_le_mul_of_nonneg_right (overlap z).1 (pos E.K₁),
        mul_nonneg (sub_nonneg.mpr (E.overlap z).2.le) (pos E.K₀)]
  have one (K : Kernel Z ℝ) [IsMarkovKernel K] (h : ∀ᵐ z ∂E.μ, ε*M K z ≤ V z) :
      Integrable (M K) E.μ := by
    have meas : StronglyMeasurable (M K) := ((measurable_id.pow_const 2).stronglyMeasurable).integral_kernel
    apply (iV.div_const ε).mono' meas.aestronglyMeasurable
    filter_upwards [h] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ M K z from integral_nonneg (fun y => sq_nonneg y))]
    exact (le_div_iff₀ he).2 ((mul_comm _ _).le.trans hz)
  exact ⟨one E.K₀ (bound.mono fun _ h => h.1), one E.K₁ (bound.mono fun _ h => h.2)⟩

theorem meanAndVarianceMoments (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    {ε : ℝ} (he : 0<ε) (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) :
    MemLp E.mean₀ 2 E.μ ∧ MemLp E.mean₁ 2 E.μ ∧ Integrable E.var₀ E.μ ∧ Integrable E.var₁ E.μ := by
  have one (K : Kernel Z ℝ) [IsMarkovKernel K] (i2 : Integrable (fun z => ∫ y,y^2 ∂K z) E.μ)
      (cond : ∀ᵐ z ∂E.μ, MemLp (id : ℝ → ℝ) 2 (K z)) :
      MemLp (fun z => meanY (K z)) 2 E.μ ∧ Integrable (fun z => variance id (K z)) E.μ := by
    have meas : StronglyMeasurable (fun z => meanY (K z)) := stronglyMeasurable_id.integral_kernel
    have v : (fun z => variance id (K z)) =ᵐ[E.μ]
        (fun z => (∫ y,y^2 ∂K z) - meanY (K z)^2) := by
      filter_upwards [cond] with z hz using variance_def' hz
    have iM : Integrable (fun z => meanY (K z)^2) E.μ := by
      apply i2.mono' (meas.pow 2).aestronglyMeasurable
      filter_upwards [v] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change meanY (K z)^2 ≤ ∫ y,y^2 ∂K z
      linarith [variance_nonneg id (K z)]
    exact ⟨(memLp_two_iff_integrable_sq meas.aestronglyMeasurable).2 iM, (i2.sub iM).congr v.symm⟩
  have moments := E.kernelSecondMoments hy he overlap
  have conditional := E.conditionalMoments hy
  have h0 := one E.K₀ moments.1 (conditional.mono fun _ h => h.1)
  have h1 := one E.K₁ moments.2 (conditional.mono fun _ h => h.2)
  exact ⟨h0.1,h1.1,h0.2,h1.2⟩

theorem liftLp {g : Z → ℝ} {r : ℝ≥0∞} (h : MemLp g r E.μ) :
    MemLp (fun w : Z × ArmObservation => g w.1) r E.joint :=
  h.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd E.μ E.kernel⟩

private def centeredD (w : Z × ArmObservation) : ℝ :=
  (if w.2.1 then 1 else 0) - E.p w.1

private def htD (w : Z × ArmObservation) : ℝ :=
  if w.2.1 then 1/E.p w.1 else -1/(1-E.p w.1)

private def weight (z : Z) : ℝ := 1/(E.p z*(1-E.p z))

private theorem boundedFeatures {ε : ℝ} (he : 0<ε) (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) :
    MemLp E.centeredD ∞ E.joint ∧ MemLp E.htD ∞ E.joint ∧ MemLp E.weight ∞ E.μ := by
  have mp : Measurable (fun w : Z × ArmObservation => E.p w.1) := E.measurable_p.comp measurable_fst
  have md : MeasurableSet {w : Z × ArmObservation | w.2.1=true} :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)
  have rd : Measurable E.centeredD :=
    (Measurable.ite md measurable_const measurable_const).sub mp
  have hd : Measurable E.htD :=
    Measurable.ite md (measurable_const.div mp) (measurable_const.div (measurable_const.sub mp))
  have wd : Measurable E.weight := measurable_const.div (E.measurable_p.mul (measurable_const.sub E.measurable_p))
  refine ⟨memLp_top_of_bound rd.aestronglyMeasurable 1 ?_,
    memLp_top_of_bound hd.aestronglyMeasurable (1/ε) ?_, memLp_top_of_bound wd.aestronglyMeasurable (1/(ε*ε)) ?_⟩
  · filter_upwards [] with w
    rcases E.overlap w.1 with ⟨hl,hr⟩
    change |(if w.2.1 then 1 else 0)-E.p w.1| ≤ 1
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  · filter_upwards [] with w
    rcases overlap w.1 with ⟨hl,hr⟩
    change |if w.2.1 then 1/E.p w.1 else -1/(1-E.p w.1)| ≤ 1/ε
    split
    · rw [abs_of_nonneg (div_nonneg zero_le_one (he.le.trans hl))]; exact one_div_le_one_div_of_le he hl
    · rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg zero_le_one (he.le.trans hr))]
      exact one_div_le_one_div_of_le he hr
  · filter_upwards [] with z
    rcases overlap z with ⟨hl,hr⟩
    have den := mul_le_mul hl hr he.le (he.le.trans hl)
    change |1/(E.p z*(1-E.p z))| ≤ _
    rw [abs_of_nonneg (div_nonneg zero_le_one ((mul_pos he he).le.trans den))]
    exact one_div_le_one_div_of_le (mul_pos he he) den

theorem integrableLossScore (m : Method) (b f v : Z → ℝ) {ε : ℝ} (he : 0<ε)
    (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    (hb : MemLp b 2 E.μ) (hf : MemLp f 2 E.μ) (hv : MemLp v 2 E.μ) :
    Integrable (E.loss m b f) E.joint ∧ Integrable (E.score m b f v) E.joint := by
  obtain ⟨hd,hh,hw⟩ := E.boundedFeatures he overlap
  let B := fun w : Z × ArmObservation => b w.1
  let F := fun w : Z × ArmObservation => f w.1
  let V := fun w : Z × ArmObservation => v w.1
  have b2 : MemLp B 2 E.joint := E.liftLp hb
  have f2 : MemLp F 2 E.joint := E.liftLp hf
  have v2 : MemLp V 2 E.joint := E.liftLp hv
  cases m with
  | wr =>
    let R := fun w => outcome w-B w-E.centeredD w*F w
    have ir : MemLp R 2 E.joint := (hy.sub b2).sub (f2.mul' hd)
    have iw := E.liftLp hw
    have is : Integrable (R*(fun w => E.centeredD w*V w)) E.joint := ir.integrable_mul (v2.mul' hd : MemLp _ 2 _)
    have il := ir.integrable_sq.mul_of_top_right iw
    have ix := is.mul_of_top_right iw
    constructor
    · convert il using 1
      funext w
      simp only [loss, observedLoss, residualSlope, residualOffset, lossWeight,
        centeredD, weight, R,B,F,outcome, Pi.mul_apply]
      ring
    · convert ix using 1
      funext w
      simp only [score, observedScore, scoreWeight, residualSlope, residualOffset,
        R,centeredD,weight,B,F,V,outcome,Pi.mul_apply]
      ring
  | ht =>
    let R := fun w => E.htD w*(outcome w-B w)-F w
    have ir : MemLp R 2 E.joint := ((hy.sub b2).mul' hh).sub f2
    constructor
    · convert ir.integrable_sq using 1
      funext w
      simp only [loss, observedLoss, residualSlope, residualOffset, lossWeight, R,htD,B,F,outcome,one_mul]
      ring
    · convert (v2.integrable_mul ir) using 1
      funext w
      simp only [score, observedScore, residualSlope, residualOffset, scoreWeight, R,htD,B,F,V,outcome,Pi.mul_apply]
      ring

/-- Theorems 3.1 and 3.2. Under uniform overlap and square integrability the
two observed-data normal equations identify the centered BLP coefficients. -/
theorem observedBLP (m : Method) (b S : Z → ℝ) (a c : ℝ) {ε : ℝ} (he : 0<ε)
    (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    (hb : MemLp b 2 E.μ) (hs : MemLp S 2 E.μ)
    (nz : (∫ z, center E.μ S z^2 ∂E.μ) ≠ 0)
    (eq0 : (∫ w, E.score m b (fun z => a+c*center E.μ S z) (fun _ => 1) w ∂E.joint) = 0)
    (eq1 : (∫ w, E.score m b (fun z => a+c*center E.μ S z) (center E.μ S) w ∂E.joint) = 0) :
    let t := fun z => E.mean₁ z-E.mean₀ z
    a = (∫ z,t z ∂E.μ) ∧ c = (∫ z,(t z-∫ w,t w ∂E.μ)*center E.μ S z ∂E.μ) /
        (∫ z,center E.μ S z^2 ∂E.μ) := by
  have ⟨m0,m1,_⟩ := E.meanAndVarianceMoments hy he overlap
  have t2 := m1.sub m0
  have x2 : MemLp (center E.μ S) 2 E.μ := hs.sub (memLp_const _)
  have f2 : MemLp (fun z => a+c*center E.μ S z) 2 E.μ := (memLp_const a).add (x2.const_mul c)
  have i0 := (E.integrableLossScore m b _ _ he overlap hy hb f2 (memLp_const (1:ℝ))).2
  have i1 := (E.integrableLossScore m b _ _ he overlap hy hb f2 x2).2
  rw [E.scoreIntegral _ _ _ _ hy i0] at eq0
  rw [E.scoreIntegral _ _ _ _ hy i1] at eq1
  exact blpIdentification E.μ m E.p E.mean₀ E.mean₁ b S a c
    (Filter.Eventually.of_forall E.overlap) (hs.integrable one_le_two) (t2.integrable one_le_two)
    (t2.integrable_mul x2) x2.integrable_sq nz eq0 eq1

/-- Theorem 3.3. Group membership may take any finite number of values. -/
theorem observedGATES {G : Type*} [Fintype G] [DecidableEq G] (m : Method) (b : Z → ℝ)
    (group : Z → G) (coef : G → ℝ) (g : G) (groups : ∀ j, MeasurableSet {z | group z = j})
    (pos : E.μ.real {z | group z=g} ≠ 0) {ε : ℝ} (he : 0<ε)
    (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    (hb : MemLp b 2 E.μ)
    (normal : (∫ w, E.score m b (fun z => coef (group z))
      (fun z => if group z=g then 1 else 0) w ∂E.joint)=0) :
    coef g = (∫ z in {z | group z=g}, E.mean₁ z-E.mean₀ z ∂E.μ) / E.μ.real {z | group z=g} := by
  classical
  have ⟨m0,m1,_⟩ := E.meanAndVarianceMoments hy he overlap
  have ix (j : G) (a : ℝ) : MemLp (fun z => if group z=j then a else 0) 2 E.μ := by
    convert ((memLp_const (μ := E.μ) (p := 2) a).indicator (groups j)) using 1
    funext z
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  have f2 : MemLp (fun z => coef (group z)) 2 E.μ := by
    have sum := memLp_finset_sum' (s := Finset.univ) (fun (j : G) _ => ix j (coef j))
    convert sum using 1
    funext z
    simp [Finset.sum_apply]
  have hi := (E.integrableLossScore m b _ _ he overlap hy hb f2 (ix g 1)).2
  rw [E.scoreIntegral _ _ _ _ hy hi] at normal
  exact gatesIdentification E.μ m E.p E.mean₀ E.mean₁ b group coef g (Filter.Eventually.of_forall E.overlap)
    (groups g) pos ((m1.sub m0).integrable one_le_two).integrableOn normal

/-- Theorem 5.1. The left side is the observed squared regression residual
integrated under the joint randomized law. Its three terms on the right depend
respectively on the proposed effect, the nuisance baseline, and arm noise. -/
theorem observedOracle (m : Method) (b f : Z → ℝ) {ε : ℝ} (he : 0<ε)
    (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    (hb : MemLp b 2 E.μ) (hf : MemLp f 2 E.μ) :
    (∫ w, E.loss m b f w ∂E.joint) =
     (∫ z,(E.mean₁ z-E.mean₀ z-f z)^2 ∂E.μ) +
     (∫ z,(optimalBaseline m (E.p z) (E.mean₀ z) (E.mean₁ z)-b z)^2/(E.p z*(1-E.p z)) ∂E.μ) +
     (∫ z,irreducible m (E.p z) (E.var₀ z) (E.var₁ z) ∂E.μ) := by
  have ⟨m0,m1,i0,i1⟩ := E.meanAndVarianceMoments hy he overlap
  have hP : MemLp E.p ∞ E.μ := memLp_top_of_bound E.measurable_p.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (E.overlap z).1.le]; exact (E.overlap z).2.le)
  have hQ : MemLp (fun z => 1-E.p z) ∞ E.μ := (memLp_const (1:ℝ)).sub hP
  have hW := (E.boundedFeatures he overlap).2.2
  have bl : MemLp (fun z => optimalBaseline m (E.p z) (E.mean₀ z) (E.mean₁ z)) 2 E.μ := by
    cases m
    · exact m0.add ((m1.sub m0).mul' hP)
    · exact m0.add ((m1.sub m0).mul' hQ)
  have baseline := (bl.sub hb).integrable_sq.mul_of_top_right hW
  have ib : Integrable (fun z => (optimalBaseline m (E.p z) (E.mean₀ z) (E.mean₁ z)-b z)^2/
      (E.p z*(1-E.p z))) E.μ := by
    convert baseline using 1
    funext z
    simp only [weight, Pi.mul_apply, Pi.sub_apply, one_div, div_eq_mul_inv]; ring
  have noise : Integrable (fun z => irreducible m (E.p z) (E.var₀ z) (E.var₁ z)) E.μ := by
    cases m with
    | wr =>
      have hi := ((i1.mul_of_top_right hP).add (i0.mul_of_top_right hQ)).mul_of_top_right hW
      convert hi using 1; funext z
      simp only [irreducible, Pi.mul_apply, Pi.add_apply, weight, one_div, div_eq_mul_inv]; ring
    | ht =>
      have hi := ((i1.mul_of_top_right hQ).add (i0.mul_of_top_right hP)).mul_of_top_right hW
      convert hi using 1; funext z
      simp only [irreducible, Pi.mul_apply, Pi.add_apply, weight]
      field_simp [(E.overlap z).1.ne', (sub_pos.mpr (E.overlap z).2).ne']
      ring
  have hL := (E.integrableLossScore m b f (fun _ => 1) he overlap hy hb hf (memLp_const _)).1
  rw [E.lossIntegral m b f hy hL]
  exact oracleDecomposition E.μ m E.p E.mean₀ E.mean₁ E.var₀ E.var₁ b f
    (Filter.Eventually.of_forall E.overlap) (((m1.sub m0).sub hf).integrable_sq) ib noise

/-- Fix a baseline and allow any class of square-integrable effect predictors.
The minimizers of the observed risk coincide with the best approximations to
the conditional effect, including when that effect lies outside the class. -/
theorem observedOracleMinimizers (m : Method) (b : Z → ℝ) {ε : ℝ} (he : 0<ε)
    (overlap : ∀ z, ε ≤ E.p z ∧ ε ≤ 1-E.p z) (hy : MemLp (outcome (Z := Z)) 2 E.joint)
    (hb : MemLp b 2 E.μ) (C : Set (Z → ℝ)) (classL2 : ∀ f ∈ C, MemLp f 2 E.μ)
    (s : Z → ℝ) (hs : s ∈ C) :
    (∀ f ∈ C, (∫ w, E.loss m b s w ∂E.joint) ≤ ∫ w, E.loss m b f w ∂E.joint) ↔
    (∀ f ∈ C, (∫ z,(E.mean₁ z-E.mean₀ z-s z)^2 ∂E.μ) ≤
      ∫ z,(E.mean₁ z-E.mean₀ z-f z)^2 ∂E.μ) := by
  exact oracleMinimizers C _ _ _ (fun f hf =>
    (E.observedOracle m b f he overlap hy hb (classL2 f hf)).trans (add_assoc _ _ _)) s hs

end Experiment

end
end GenericML.Population
