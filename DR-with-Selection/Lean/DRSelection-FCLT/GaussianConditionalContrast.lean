import GaussianProjectionLimit
import GaussianEnvelope
import CondBLTransfer

/-! A Gaussian multiplier contrast with a consistent conditional variance has
the conditional weak limit of Appendix D. The distance between laws is the
supremum over the whole unit bounded-Lipschitz class. -/
open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Bootstrap
open scoped Topology NNReal
noncomputable section
namespace DRSelection.Inference
private abbrev γ := gaussianReal 0 1

private theorem abs_integrable : Integrable (fun x : ℝ => |x|) γ := by
  unfold γ
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => lt_top_iff_ne_top.2 gaussianPDF_ne_top)]
  simpa only [toReal_gaussianPDF,smul_eq_mul] using DRSelection.Gaussian.integrable_pdf_mul_abs

private theorem scale_map (s : ℝ≥0) :
    γ.map (fun z : ℝ => Real.sqrt (s:ℝ)*z) = gaussianReal 0 s := by
  have hs : (⟨Real.sqrt (s:ℝ)^2,sq_nonneg _⟩ : ℝ≥0) = s := Subtype.ext (Real.sq_sqrt s.2)
  simpa [hs] using gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (s:ℝ))

/-- Coupling the two variances with one Gaussian draw gives a uniform test bound. -/
theorem gaussian_contrast_lawGap_bound {W : Type*} [MeasurableSpace W] (Q : Measure W)
    [IsProbabilityMeasure Q] (X : W → ℝ) (hX : AEMeasurable X Q) (s v : ℝ≥0)
    (hN : Q.map X = gaussianReal 0 s) :
    lawGap Q X (gaussianReal 0 v) ≤
      |Real.sqrt (s:ℝ)-Real.sqrt (v:ℝ)| * ∫ z, |z| ∂γ := by
  apply ciSup_le
  intro h
  have hm (u : ℝ≥0) : Measurable (fun z : ℝ => Real.sqrt (u:ℝ) * z) := by fun_prop
  have integral_test (u : ℝ≥0) : (∫ z, h.test z ∂gaussianReal 0 u) = ∫ z, h.test (Real.sqrt (u:ℝ)*z) ∂γ := by
    rw [← scale_map u]
    exact integral_map (hm u).aemeasurable h.lip.continuous.aestronglyMeasurable
  have hq : (∫ w, h.test (X w) ∂Q) = ∫ z, h.test z ∂gaussianReal 0 s := by
    rw [← hN]
    exact (integral_map hX h.lip.continuous.aestronglyMeasurable).symm
  have hi (u : ℝ≥0) : Integrable (fun z => h.test (Real.sqrt (u:ℝ)*z)) γ :=
    (integrable_const (μ := γ) (1:ℝ)).mono' (h.lip.continuous.measurable.comp (hm u)).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using h.bound (Real.sqrt (u:ℝ)*z))
  rw [hq,integral_test s,integral_test v,← integral_sub (hi s) (hi v),← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (abs_integrable.const_mul |Real.sqrt (s:ℝ)-Real.sqrt (v:ℝ)|)
  filter_upwards with z
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq, ← sub_mul, abs_mul] using
    h.lip.dist_le_mul (Real.sqrt (s:ℝ)*z) (Real.sqrt (v:ℝ)*z)

/-- Consistency of the conditional variance in outer data probability suffices
for bounded-Lipschitz convergence of the conditional scalar law. -/
theorem gaussian_contrast_conditional_limit
    {D W : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]
    (X : ∀ n, D n → W n → ℝ) (hm : ∀ n d, AEMeasurable (X n d) (Q n))
    (s : ∀ n, D n → ℝ≥0) (v : ℝ≥0)
    (hN : ∀ n d, (Q n).map (X n d) = gaussianReal 0 (s n d))
    (hvar : VanishesInOuterProbability P (fun n d => dist (s n d) v)) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (X n d) (gaussianReal 0 v)) := by
  intro ε hε
  let M := ∫ z, |z| ∂γ
  let F := fun u : ℝ≥0 => |Real.sqrt (u:ℝ)-Real.sqrt (v:ℝ)| * M
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := v)) ε hε
  have hz : F v = 0 := by simp [F]
  have sub (n : ℕ) : {d | ε < lawGap (Q n) (X n d) (gaussianReal 0 v)} ⊆
      {d | δ/2 < dist (s n d) v} := by
    intro d he
    by_contra! hh
    change ¬ δ/2 < dist (s n d) v at hh
    have hsmall := hd (show dist (s n d) v < δ by linarith)
    rw [hz,Real.dist_eq,sub_zero] at hsmall
    have hb := gaussian_contrast_lawGap_bound (Q n) (X n d) (hm n d) (s n d) v (hN n d)
    exact (not_lt_of_ge (le_trans hb ((le_abs_self _).trans hsmall.le))) he
  exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono (sub n))
    (hvar (δ/2) (by linarith))
end DRSelection.Inference
