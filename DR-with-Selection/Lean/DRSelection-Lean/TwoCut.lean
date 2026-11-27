import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! The injectivity argument behind (2.9), in the conditional-index coordinates.
The integration measure absorbs the selection-score density. -/
open Set MeasureTheory
namespace DRSelection
namespace TwoCut

private theorem setIntegral_lt {μ : Measure ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hs : MeasurableSet s) (mass : 0 < μ s)
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hlt : ∀ x ∈ s, f x < g x) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  have hn : 0 ≤ᵐ[μ.restrict s] fun x => g x - f x :=
    (ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx => (sub_pos.mpr (hlt x hx)).le)
  have hsupport : s ⊆ Function.support (fun x => g x - f x) ∩ s :=
    fun x hx => ⟨ne_of_gt (sub_pos.mpr (hlt x hx)), hx⟩
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hn (hg.sub hf)).2
    (mass.trans_le (measure_mono hsupport))
  simpa only [integral_sub hg hf, sub_pos] using hpos

/-- Two cumulative selection moments identify both affine-index coefficients.
The link is strictly increasing. The measure has no atoms and gives positive
mass to the lower tail and to the interval between the two cutoffs. -/
theorem identify {μ : Measure ℝ} [NoAtoms μ]
    {L : ℝ → ℝ} (hm : StrictMono L) {a b A B c d : ℝ}
    (cuts : c < d) (massL : 0 < μ (Iio c)) (massR : 0 < μ (Ioc c d))
    (hf : Integrable (fun x => L (a + b*x)) μ)
    (hg : Integrable (fun x => L (A + B*x)) μ)
    (h₁ : ∫ x in Iic c, L (a+b*x) ∂μ = ∫ x in Iic c, L (A+B*x) ∂μ)
    (h₂ : ∫ x in Iic d, L (a+b*x) ∂μ = ∫ x in Iic d, L (A+B*x) ∂μ) :
    a = A ∧ b = B := by
  let f := fun x : ℝ => L (a+b*x)
  let g := fun x : ℝ => L (A+B*x)
  change (∫ x in Iic c, f x ∂μ) = ∫ x in Iic c, g x ∂μ at h₁
  change (∫ x in Iic d, f x ∂μ) = ∫ x in Iic d, g x ∂μ at h₂
  have hl : (∫ x in Iio c, f x ∂μ) = ∫ x in Iio c, g x ∂μ := by
    simpa only [integral_Iic_eq_integral_Iio] using h₁
  have hdj : Disjoint (Iic c) (Ioc c d) := Set.disjoint_left.mpr (fun _ h k => (not_lt.mpr h) k.1)
  have split (v : ℝ → ℝ) (hv : Integrable v μ) :
      (∫ x in Iic d, v x ∂μ) = (∫ x in Iic c, v x ∂μ) + ∫ x in Ioc c d, v x ∂μ := by
    rw [← Iic_union_Ioc_eq_Iic cuts.le]
    exact setIntegral_union hdj measurableSet_Ioc hv.integrableOn hv.integrableOn
  rw [split f hf, split g hg, h₁] at h₂
  have hr := add_left_cancel h₂
  have leftFG : ¬ (∀ x ∈ Iio c, a+b*x < A+B*x) := fun h =>
    (setIntegral_lt measurableSet_Iio massL hf.integrableOn hg.integrableOn
      (fun x hx => hm (h x hx))).ne hl
  have leftGF : ¬ (∀ x ∈ Iio c, A+B*x < a+b*x) := fun h =>
    (setIntegral_lt measurableSet_Iio massL hg.integrableOn hf.integrableOn
      (fun x hx => hm (h x hx))).ne hl.symm
  have rightFG : ¬ (∀ x ∈ Ioc c d, a+b*x < A+B*x) := fun h =>
    (setIntegral_lt measurableSet_Ioc massR hf.integrableOn hg.integrableOn
      (fun x hx => hm (h x hx))).ne hr
  have rightGF : ¬ (∀ x ∈ Ioc c d, A+B*x < a+b*x) := fun h =>
    (setIntegral_lt measurableSet_Ioc massR hg.integrableOn hf.integrableOn
      (fun x hx => hm (h x hx))).ne hr.symm
  have hb : b = B := by
    rcases lt_trichotomy b B with hb | hb | hb
    · by_cases hc : a+b*c ≤ A+B*c
      · exact False.elim (rightFG fun x hx => by nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx.1)])
      · exact False.elim (leftGF fun x hx => by nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx)])
    · exact hb
    · by_cases hc : A+B*c ≤ a+b*c
      · exact False.elim (rightGF fun x hx => by nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx.1)])
      · exact False.elim (leftFG fun x hx => by nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx)])
  refine ⟨?_,hb⟩
  subst B
  exact le_antisymm (le_of_not_gt fun h => leftGF fun x _ => by linarith)
    (le_of_not_gt fun h => leftFG fun x _ => by linarith)

end TwoCut
end DRSelection

#print axioms DRSelection.TwoCut.identify
