import ExtremalQR.StochasticArgmin
import ExtremalQR.PaperDesignDrift

/-! A finite vector of sample design means can be subtracted from the
joint hinge integrals on their original probability space. -/
open Filter Set MeasureTheory ProbabilityTheory Metric
open scoped Topology Classical BoundedContinuousFunction ENNReal
namespace ExtremalQR.Extreme
noncomputable section

theorem weak_subtract_design {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → Fin d → ℝ) (mX : ∀ n, Measurable (X n)) (Y : Ω' → Fin d → ℝ) (mY : AEMeasurable Y Q)
    (hinges : ∀ f : (Fin d → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (X n w) ∂P) atTop
      (𝓝 (∫ w, f (Y w) ∂Q))) (D : ℕ → Ω → Fin d → ℝ) (mD : ∀ n, Measurable (D n)) (c : Fin d → ℝ)
    (intg : ∀ n i, Integrable (fun w => |D n w i-c i|) P)
    (drift : ∀ i, Tendsto (fun n => ∫ w, |D n w i-c i| ∂P) atTop (𝓝 0)) :
    ∀ f : (Fin d → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (X n w-D n w) ∂P) atTop
      (𝓝 (∫ w, f (Y w-c) ∂Q)) := by
  let p : ProbabilityMeasure Ω := ⟨P,inferInstance⟩
  let q : ProbabilityMeasure Ω' := ⟨Q,inferInstance⟩
  let laws := fun n => p.map (mX n).aemeasurable
  have weak : Tendsto laws atTop (𝓝 (q.map mY)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun n => ∫ z, f z ∂(P.map (X n))) atTop (𝓝 (∫ z, f z ∂(Q.map Y)))
    simpa only [integral_map (mX _).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map mY f.continuous.aestronglyMeasurable] using hinges f
  let shift := fun z : Fin d → ℝ => z-c
  have cs : Continuous shift := continuous_id.sub continuous_const
  have old := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous laws (q.map mY) weak cs
  have fixed : Tendsto (fun n => p.map ((mX n).sub (measurable_const (a := c))).aemeasurable)
      atTop (𝓝 (q.map (cs.measurable.comp_aemeasurable mY))) := by
    convert old using 1
    · funext n
      apply Subtype.ext
      exact (AEMeasurable.map_map_of_aemeasurable cs.measurable.aemeasurable (mX n).aemeasurable).symm
    · congr 1
      apply Subtype.ext
      exact (AEMeasurable.map_map_of_aemeasurable cs.measurable.aemeasurable mY).symm
  let target := q.map (cs.measurable.comp_aemeasurable mY)
  have full : Tendsto (fun n => p.map ((mX n).sub (mD n)).aemeasurable) atTop (𝓝 target) := by
    apply StochasticArgmin.weak_of_close p (fun n w => X n w-D n w) (fun n w => X n w-c)
      (fun n => (mX n).sub (mD n)) (fun n => (mX n).sub measurable_const) target fixed
    intro r hr
    let E := fun n => {w | r ≤ dist (X n w-D n w) (X n w-c)}
    let L := fun n w => ∑ i, |D n w i-c i|
    have mass (n) : P.real (E n) ≤ (∑ i, ∫ w, |D n w i-c i| ∂P)/r := by
      have incl : E n ⊆ {w | r ≤ L n w} := by
        intro w hw
        change r ≤ dist (X n w-D n w) (X n w-c) at hw
        change r ≤ ∑ i, |D n w i-c i|
        apply hw.trans
        apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
        intro i
        change |(X n w i-D n w i)-(X n w i-c i)| ≤ _
        rw [show (X n w i-D n w i)-(X n w i-c i) = -(D n w i-c i) by ring,abs_neg]
        exact Finset.single_le_sum (f := fun j => |D n w j-c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have mk := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := L n)
        (.of_forall fun w => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (integrable_finset_sum Finset.univ fun i _ => intg n i) r
      rw [integral_finset_sum _ (fun i _ => intg n i)] at mk
      exact (measureReal_mono incl).trans ((le_div_iff₀ hr).mpr (by rwa [mul_comm]))
    have lim : Tendsto (fun n => (∑ i, ∫ w, |D n w i-c i| ∂P)/r) atTop (𝓝 0) := by
      simpa using (tendsto_finset_sum Finset.univ (fun i _ => drift i)).div_const r
    have b := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (squeeze_zero (fun n => measureReal_nonneg (μ := P) (s := E n)) mass lim)
    change Tendsto (fun n => P (E n)) atTop (𝓝 0)
    simpa only [Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top P _),ENNReal.ofReal_zero] using b
  intro f
  have res := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp full f
  change Tendsto (fun n => ∫ z, f z ∂(P.map (fun w => X n w-D n w))) atTop
    (𝓝 (∫ z, f z ∂(Q.map (fun w => Y w-c)))) at res
  simpa only [
    integral_map ((mX _).sub (mD _)).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (mY.sub (aemeasurable_const (b := c))) f.continuous.aestronglyMeasurable] using res
end
end ExtremalQR.Extreme
