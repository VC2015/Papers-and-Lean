import FittedHessianField
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open Set MeasureTheory ProbabilityTheory
open DRSelection.Fit DRSelection.FCLT.Brackets DRSelection.ScoreIncrements
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace DRSelection.TwoStep

variable {Z W Ω : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]

/-- Integrating the selected density over a threshold interval and over
covariates gives the unconditional strip bound used by the score processes.
The propensity stays inside the conditional probability calculation. -/
theorem selected_kernel_strip (P : Measure Z) [IsProbabilityMeasure P] (κ : Kernel Z W) [IsMarkovKernel κ]
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (M : ℝ) (hM : 0 ≤ M)
    (f : Z → ℝ → ℝ)
    (density : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → ∀ᵐ z ∂P,
      (κ z).real (band D Y l u) = (κ z).real D * ∫ v in Ioc l u, f z v)
    (regular : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → ∀ᵐ z ∂P,
      IntegrableOn (f z) (Ioc l u) ∧ ∀ v ∈ Ioc l u, 0 ≤ f z v ∧ f z v ≤ M)
    (l u : ℝ) (hl : 0 ≤ l) (order : l ≤ u) (hu : u ≤ 1) :
    (P ⊗ₘ κ).real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l) := by
  let E : Set (Z × W) := strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u
  have mE : MeasurableSet E := (hD.preimage measurable_snd).inter
    ((measurableSet_lt measurable_const (hY.comp measurable_snd)).inter
      (measurableSet_le (hY.comp measurable_snd) measurable_const))
  have point : ∀ᵐ z ∂P, (κ z) (Prod.mk z ⁻¹' E) ≤ ENNReal.ofReal (M*(u-l)) := by
    filter_upwards [density l u hl order hu,regular l u hl order hu] with z hz hd
    have sub := band_mass_of_selected_density (κ z) D Y l u M ((κ z).real D)
      ⟨measureReal_nonneg,measureReal_le_one⟩ (f z) (by simpa [min_eq_left order,max_eq_right order] using hz)
      (by simpa [min_eq_left order,max_eq_right order] using hd.1)
      (by simpa [min_eq_left order,max_eq_right order] using hd.2)
    have events : Prod.mk z ⁻¹' E = band D Y l u := by
      ext w
      simp [E,strip,band,min_eq_left order,max_eq_right order, and_assoc]
      tauto
    rw [events,← ENNReal.ofReal_toReal (measure_ne_top (κ z) _)]
    apply ENNReal.ofReal_le_ofReal
    simpa [abs_of_nonpos (sub_nonpos.mpr order),neg_sub] using sub
  have bound : (P ⊗ₘ κ) E ≤ ENNReal.ofReal (M*(u-l)) := by
    rw [Measure.compProd_apply mE]
    simpa using lintegral_mono_ae point
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hM (sub_nonneg.mpr order)))

noncomputable def iidCellSample (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (mx : ∀ i, Measurable (X i)) (iid : iIndepFun X μ)
    (law : ∀ i, μ.map (X i)=P) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (M : ℝ) (hM : 0 ≤ M) (stripMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      P.real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l)) : CellSample μ P X D Y :=
  ⟨fun _ _ h => iid.indepFun h,fun i => ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩,
    ⟨(mx 0).aemeasurable,aemeasurable_id,by simp [law]⟩,hD,hY,M,hM,stripMass⟩

end DRSelection.TwoStep
