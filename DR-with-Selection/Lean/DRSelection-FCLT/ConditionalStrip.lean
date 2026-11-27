import SelectedRankLLN
import ScoreIncrements

/-! A bounded conditional density among selected observations implies
the unconditional strip bound used in the compact-score modulus. -/
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace DRSelection.FCLT.Brackets

theorem strip_bound_of_selected_density {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel Z W) [IsMarkovKernel κ]
    (D : Set W) (Y : W → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (p : Z → ℝ) (f : Z → ℝ → ℝ) (M : ℝ)
    (h : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → ∀ᵐ z ∂μ,
      p z ∈ Icc (0:ℝ) 1 ∧ (κ z).real (strip D Y l u) = p z * ∫ v in Ioc l u, f z v ∧
      IntegrableOn (f z) (Ioc l u) ∧ ∀ v ∈ Ioc l u, 0 ≤ f z v ∧ f z v ≤ M)
    {l u : ℝ} (hl : 0 ≤ l) (ho : l ≤ u) (hu : u ≤ 1) :
    (μ ⊗ₘ κ).real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l) := by
  let A := strip D Y l u
  have hA : MeasurableSet A := hD.inter ((measurableSet_lt measurable_const hY).inter
    (measurableSet_le hY measurable_const))
  let S : Set (Z × W) := Prod.snd ⁻¹' A
  have hS : MeasurableSet S := hA.preimage measurable_snd
  have intInd : Integrable (S.indicator (1 : Z × W → ℝ)) (μ ⊗ₘ κ) := (integrable_const 1).indicator hS
  have cond : ∀ᵐ z ∂μ, (κ z).real A ≤ M*(u-l) := by
    filter_upwards [h l u hl ho hu] with z hz
    have same : ScoreIncrements.band D Y l u = A := by
      ext w
      simp [ScoreIncrements.band,A,strip,min_eq_left ho,max_eq_right ho,and_assoc]
      tauto
    have mass : (κ z).real (ScoreIncrements.band D Y l u) =
        p z * ∫ v in Ioc (min l u) (max l u), f z v := by
      simpa only [same,min_eq_left ho,max_eq_right ho] using hz.2.1
    have aux := ScoreIncrements.band_mass_of_selected_density (κ z) D Y l u M (p z) hz.1 (f z) mass
      (by simpa only [min_eq_left ho,max_eq_right ho] using hz.2.2.1)
      (by simpa only [min_eq_left ho,max_eq_right ho] using hz.2.2.2)
    rw [same,abs_of_nonpos (sub_nonpos.mpr ho)] at aux
    linarith
  change (μ ⊗ₘ κ).real S ≤ _
  rw [← integral_indicator_one hS, Measure.integral_compProd intInd]
  have inner (z : Z) : (∫ w, S.indicator (1 : Z × W → ℝ) (z,w) ∂κ z) = (κ z).real A :=
    integral_indicator_one hA
  simp_rw [inner]
  calc
    _ ≤ ∫ _ : Z, M*(u-l) ∂μ := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => measureReal_nonneg) (integrable_const _) cond
    _ = _ := by simp

end DRSelection.FCLT.Brackets
