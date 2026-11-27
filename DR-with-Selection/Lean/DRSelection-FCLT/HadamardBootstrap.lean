import HadamardWeak
import CondBLTransfer
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Conditional functional delta method for the product of the data and
multiplier laws. A measurable majorant of a joint exceptional set allows
the Fubini and Markov argument to use joint outer probabilities. -/

open Set MeasureTheory Filter DRSelection.Bootstrap
open scoped Topology ENNReal
noncomputable section
namespace DRSelection.HadamardDelta

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

/-- Rescaling tests by 1+‖L‖ turns every test of LZ into a unit bounded
Lipschitz test of Z. -/
theorem lawGap_linear {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q]
    (X : W → E) (μ : Measure E) [IsProbabilityMeasure μ] (L : E →L[ℝ] F) :
    lawGap Q (fun w => L (X w)) (μ.map L) ≤ (1+‖L‖)*lawGap Q X μ := by
  let C := (1+‖L‖)
  have hC : 0 < C := by dsimp [C]; positivity
  apply ciSup_le
  intro h
  let g : BLTest E := {
    test := fun v => h.test (L v)/C
    bound := fun v => by
      rw [abs_div,abs_of_pos hC,div_le_iff₀ hC,one_mul]
      exact (h.bound _).trans (by dsimp [C]; linarith [norm_nonneg L])
    lip := LipschitzWith.of_dist_le_mul fun v w => by
      simp only [NNReal.coe_one,one_mul,Real.dist_eq,← sub_div,abs_div,abs_of_pos hC]
      apply (div_le_iff₀ hC).2
      have hh := h.lip.dist_le_mul (L v) (L w)
      have hL := L.lipschitz.dist_le_mul v w
      simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hh
      apply hh.trans (hL.trans _)
      dsimp [C]; nlinarith [dist_nonneg (x:=v) (y:=w)] }
  have hpush : (∫ v, h.test v ∂μ.map L) = ∫ z, h.test (L z) ∂μ :=
    integral_map L.continuous.measurable.aemeasurable h.lip.continuous.aestronglyMeasurable
  rw [hpush]
  have hh := test_gap_le (Q:=Q) (X:=X) (L:=μ) g
  change |(∫ w, h.test (L (X w))/C ∂Q) - (∫ v, h.test (L v)/C ∂μ)| ≤ _ at hh
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos hC] at hh
  simpa [C,mul_comm] using (div_le_iff₀ hC).mp hh

/-- A product-outer-probability bound on an arbitrary set controls the outer
data probability of a large conditional section probability. -/
theorem outer_section_markov {A W : Type*} [MeasurableSpace A] [MeasurableSpace W]
    (P : Measure A) [IsProbabilityMeasure P] (Q : Measure W) [IsProbabilityMeasure Q]
    (S : Set (A × W)) {η : ℝ} (hη : 0 < η) :
    P.real {d | η < Q.real (Prod.mk d ⁻¹' S)} ≤ (P.prod Q).real S / η := by
  let H := toMeasurable (P.prod Q) S
  have hm : MeasurableSet H := measurableSet_toMeasurable _ _
  have hsub (d : A) : Prod.mk d ⁻¹' S ⊆ Prod.mk d ⁻¹' H :=
    preimage_mono (subset_toMeasurable _ _)
  let p := fun d : A => Q (Prod.mk d ⁻¹' H)
  have hmark := mul_meas_ge_le_lintegral (μ:=P) (measurable_measure_prodMk_left (ν:=Q) hm)
    (ENNReal.ofReal η)
  change ENNReal.ofReal η * P {d | ENNReal.ofReal η ≤ p d} ≤ _ at hmark
  rw [← Measure.prod_apply hm, measure_toMeasurable] at hmark
  have hevent : {d | η < Q.real (Prod.mk d ⁻¹' S)} ⊆ {d | ENNReal.ofReal η ≤ p d} := by
    intro d hd
    change ENNReal.ofReal η ≤ Q (Prod.mk d ⁻¹' H)
    apply (ENNReal.ofReal_le_ofReal hd.le).trans
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact measure_mono (hsub d)
  have hprod : ENNReal.ofReal η * P {d | η < Q.real (Prod.mk d ⁻¹' S)} ≤ (P.prod Q) S :=
    (mul_le_mul_left' (measure_mono hevent) _).trans hmark
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hprod
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hη.le] at hreal
  exact (le_div_iff₀ hη).mpr (by simpa [measureReal_def,mul_comm] using hreal)

variable {A W : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (W n)]
  (P : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (P n)]
  (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]

/-- Convergence to zero in joint outer probability implies convergence to
zero in conditional outer probability, in outer probability over the data. -/
theorem conditional_of_joint (S : ∀ n, Set (A n × W n))
    (h : Tendsto (fun n => (P n |>.prod (Q n)) (S n)) atTop (𝓝 0)) :
    VanishesInOuterProbability P (fun n d => (Q n).real (Prod.mk d ⁻¹' S n)) := by
  intro η hη
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hz : Tendsto (fun n => (P n |>.prod (Q n)).real (S n) / η) atTop (𝓝 0) := by
    simpa [measureReal_def,Function.comp_def] using hr.div_const η
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => outer_section_markov (P n) (Q n) (S n) hη) hz

/-- Push the conditional input law through the derivative and replace the
linear increment with the actual bootstrap statistic. -/
theorem conditional_delta_transfer (μ : Measure E) [IsProbabilityMeasure μ] (L : E →L[ℝ] F)
    (B : ∀ n, A n → W n → E) (Y : ∀ n, A n → W n → F)
    (hB : ∀ n d, AEMeasurable (B n d) (Q n)) (hY : ∀ n d, AEMeasurable (Y n d) (Q n))
    (hweak : VanishesInOuterProbability P (fun n d => lawGap (Q n) (B n d) μ))
    (hrem : ∀ δ > 0, VanishesInOuterProbability P (fun n d =>
      (Q n).real {w | δ < dist (Y n d w) (L (B n d w))})) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (Y n d) (μ.map L)) := by
  letI : IsProbabilityMeasure (μ.map L) := isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  apply conditional_law_transfer P Q (μ.map L) Y (fun n d w => L (B n d w)) _ _ _ hrem
  · intro n d h
    exact (h.lip.continuous.measurable.comp_aemeasurable (hY n d)).aestronglyMeasurable
  · intro n d h
    exact ((h.lip.continuous.comp L.continuous).measurable.comp_aemeasurable (hB n d)).aestronglyMeasurable
  · intro ε hε
    have hC : 0 < 1+‖L‖ := by positivity
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (hweak _ (div_pos hε hC))
    intro n
    apply measureReal_mono (μ:=P n) _ (measure_ne_top _ _)
    intro d hd
    apply (div_lt_iff₀ hC).mpr
    simpa [mul_comm] using lt_of_lt_of_le hd (lawGap_linear (Q n) (B n d) μ L)

/-- The joint experiment samples the data and then an independent multiplier
draw. The direction can depend on both. -/
noncomputable def productLaw (n : ℕ) : ProbabilityMeasure (A n × W n) := ⟨(P n).prod (Q n),inferInstance⟩

/-- Conditional delta method. The multiplier increment converges conditionally,
while the data direction and the sum direction converge in law on the joint
experiment to tight tangent-supported laws. Both perturbed parameter values
belong to the functional's domain with probability tending to one. -/
theorem conditional_delta_method
    (base : ∀ n, A n → E) (B : ∀ n, A n → W n → E)
    {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F} {t : ℕ → ℝ}
    (hF : HasTangentialDeriv f D T x L)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (hbase : ∀ n, AEMeasurable (fun p : A n × W n => base n p.1) (productLaw P Q n))
    (hsum : ∀ n, AEMeasurable (fun p : A n × W n => base n p.1 + B n p.1 p.2) (productLaw P Q n))
    (hB : ∀ n d, AEMeasurable (B n d) (Q n))
    (hY : ∀ n d, AEMeasurable (fun w => change f (x+t n • base n d) (t n) (B n d w)) (Q n))
    (μ ν ξ : ProbabilityMeasure E)
    (hμ : Tendsto (fun n => (productLaw P Q n).map (hbase n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (productLaw P Q n).map (hsum n)) atTop (𝓝 ν))
    (tμ : TightIn μ T) (tν : TightIn ν T)
    (hD : Tendsto (fun n => (P n |>.prod (Q n)) {p | x+t n • base n p.1 ∉ D}) atTop (𝓝 0))
    (hDb : Tendsto (fun n => (P n |>.prod (Q n))
        {p | (x+t n • base n p.1)+t n • B n p.1 p.2 ∉ D}) atTop (𝓝 0))
    (hξ : VanishesInOuterProbability P (fun n d => lawGap (Q n) (B n d) ξ)) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n)
        (fun w => change f (x+t n • base n d) (t n) (B n d w)) ((ξ : Measure E).map L)) := by
  apply conditional_delta_transfer P Q (ξ : Measure E) L B _ hB hY hξ
  intro δ hδ
  let S (n : ℕ) := {p : A n × W n |
    δ < dist (change f (x+t n • base n p.1) (t n) (B n p.1 p.2)) (L (B n p.1 p.2))}
  apply conditional_of_joint P Q S
  have h := bootstrap_remainder_in_probability (productLaw P Q) (fun n p => base n p.1) hbase
    (fun n p => B n p.1 p.2) hsum hF ht hp hμ hν tμ tν hD hDb δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le _)
  intro n
  apply measure_mono
  intro p hp'
  exact (show δ < _ by simpa only [S,mem_setOf_eq,dist_eq_norm_sub] using hp').le

end DRSelection.HadamardDelta
