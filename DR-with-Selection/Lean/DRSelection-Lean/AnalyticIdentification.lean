import GaussianRepresentation
import Mathlib.Analysis.Analytic.Uniqueness

/-! Identification by analytic continuation at a fixed outcome threshold. -/

open Set Filter MeasureTheory
open scoped Topology

namespace DRSelection.Gaussian

/-- As the selection threshold tends to infinity, the two Fréchet bounds converge
to the latent outcome probability, including when the correlation varies with the threshold. -/
theorem curve_tendsto_marginal (m : ℝ) (r : ℝ → ℝ)
    (hr : ∀ v, r v ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun v => curve m v (r v)) atTop (𝓝 (Phi m)) := by
  have hlow : Tendsto (fun v => Phi m + Phi v - 1) atTop (𝓝 (Phi m)) := by
    simpa using ((tendsto_const_nhds (x := Phi m)).add phi_atTop).sub_const 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow
    (tendsto_const_nhds (x := Phi m))
  · intro v
    have h := (curve_strictMonoOn m v).monotoneOn
      (show -1 ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num) (hr v) (hr v).1
    rw [curve_neg_one] at h
    exact (le_max_right _ _).trans h
  · intro v
    have h := (curve_strictMonoOn m v).monotoneOn (hr v)
      (show 1 ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num) (hr v).2
    rw [curve_one] at h
    exact h.trans (min_le_left _ _)

/-- If two analytic joint-probability curves agree on a nonempty open interval
of observable selection thresholds, they identify the same latent outcome score
and the same correlation at every finite threshold. -/
theorem analytic_identification (m m' : ℝ) (r r' : ℝ → ℝ)
    (hr : ∀ v, r v ∈ Icc (-1 : ℝ) 1) (hr' : ∀ v, r' v ∈ Icc (-1 : ℝ) 1)
    (ha : AnalyticOnNhd ℝ (fun v => curve m v (r v)) univ)
    (ha' : AnalyticOnNhd ℝ (fun v => curve m' v (r' v)) univ)
    {a b : ℝ} (hab : a < b)
    (hobs : EqOn (fun v => curve m v (r v)) (fun v => curve m' v (r' v)) (Ioo a b)) :
    m = m' ∧ r = r' := by
  obtain ⟨v, hav, hvb⟩ := exists_between hab
  have hlocal : (fun w => curve m w (r w)) =ᶠ[𝓝 v] (fun w => curve m' w (r' w)) := by
    filter_upwards [Ioo_mem_nhds hav hvb] with w hw using hobs hw
  have hall := ha.eq_of_eventuallyEq ha' hlocal
  have hlim := curve_tendsto_marginal m r hr
  rw [hall] at hlim
  have hm := phi_strictMono.injective (tendsto_nhds_unique hlim (curve_tendsto_marginal m' r' hr'))
  subst m'
  exact ⟨rfl, funext (fun w => (curve_strictMonoOn m w).injOn (hr w) (hr' w) (congrFun hall w))⟩

/-- Continuous versions of a conditional probability agree at each point of the
instrument law's support, since disagreement would persist on a neighborhood. -/
theorem eqOn_of_ae_eq_on_support {μ : Measure ℝ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hs : ∀ x ∈ s, ∀ U ∈ 𝓝 x, 0 < μ U) (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[μ] g) : EqOn f g s := by
  intro x hx
  by_contra h
  have hopen : IsOpen {w | f w ≠ g w} := (isClosed_eq hf hg).isOpen_compl
  have hpos := hs x hx _ (hopen.mem_nhds h)
  exact hpos.ne' (ae_iff.mp he)

/-- Identification from almost-everywhere agreement under the instrument law.
Every neighborhood of each point of the observed interval has positive mass. -/
theorem analytic_identification_ae (μ : Measure ℝ) (m m' : ℝ) (r r' : ℝ → ℝ)
    (hr : ∀ v, r v ∈ Icc (-1 : ℝ) 1) (hr' : ∀ v, r' v ∈ Icc (-1 : ℝ) 1)
    (ha : AnalyticOnNhd ℝ (fun v => curve m v (r v)) univ)
    (ha' : AnalyticOnNhd ℝ (fun v => curve m' v (r' v)) univ)
    {a b : ℝ} (hab : a < b) (hs : ∀ x ∈ Ioo a b, ∀ U ∈ 𝓝 x, 0 < μ U)
    (hobs : (fun v => curve m v (r v)) =ᵐ[μ] (fun v => curve m' v (r' v))) :
    m = m' ∧ r = r' := by
  apply analytic_identification m m' r r' hr hr' ha ha' hab
  apply eqOn_of_ae_eq_on_support hs _ _ hobs
  · exact continuous_iff_continuousAt.mpr (fun x => (ha x (mem_univ x)).continuousAt)
  · exact continuous_iff_continuousAt.mpr (fun x => (ha' x (mem_univ x)).continuousAt)

/-- At perfect positive correlation, distinct outcome scores 1 and 2 give the
same observed probabilities on the interval (0,1), despite the analyticity of
the constant correlation. -/
theorem endpoint_counterexample :
    AnalyticOnNhd ℝ (fun _ : ℝ => (1 : ℝ)) univ ∧
    (1 : ℝ) ≠ 2 ∧ EqOn (fun v => curve 1 v 1) (fun v => curve 2 v 1) (Ioo (0 : ℝ) 1) := by
  refine ⟨analyticOnNhd_const, by norm_num, ?_⟩
  intro v hv
  have hv₁ : v ≤ 1 := hv.2.le
  have hv₂ : v ≤ 2 := by linarith
  simp only [curve_one, min_eq_right (phi_strictMono.monotone hv₁),
    min_eq_right (phi_strictMono.monotone hv₂)]

end DRSelection.Gaussian
