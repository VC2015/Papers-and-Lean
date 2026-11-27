import ConditionZTopology
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel

open Set Filter Metric
open scoped Topology
namespace DRSelection.ConditionZ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : ℝ × E → F} {J : ℝ × E → (ℝ × E →L[ℝ] F)} {T : Set ℝ} {θ : ℝ → E}

/-- The parameter derivative holds the threshold fixed. -/
noncomputable def parameterDerivative (J : ℝ × E → (ℝ × E →L[ℝ] F)) (θ : ℝ → E) (t : ℝ) :
    E →L[ℝ] F := (J (t,θ t)).comp (ContinuousLinearMap.inr ℝ ℝ E)

private theorem graph_jacobian_continuous (hc : ContinuousOn θ T)
    (hJ : ∀ t ∈ T, ContinuousAt J (t,θ t)) :
    Continuous (fun t : T => J (t,θ t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hJ t t.property).tendsto.comp ((continuous_subtype_val.prodMk hc.restrict).continuousAt (x := t)).tendsto

theorem partial_continuous (hc : ContinuousOn θ T)
    (hJ : ∀ t ∈ T, ContinuousAt J (t,θ t)) :
    ContinuousOn (parameterDerivative J θ) T := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact ((ContinuousLinearMap.inr ℝ ℝ E).precomp F).continuous.comp
    (graph_jacobian_continuous hc hJ)

/-- Strict differentiability compares the score at two nearby points. Applied
at the graph of the root, it controls a perturbed root and its unperturbed
value even when the threshold varies. Compactness makes the bound uniform. -/
theorem uniform_increment (hT : IsCompact T) (hc : ContinuousOn θ T)
    (der : ∀ t ∈ T, ∀ᶠ p in 𝓝 (t,θ t), HasFDerivAt Ψ (J p) p)
    (hJ : ∀ t ∈ T, ContinuousAt J (t,θ t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ T, ∀ v : E, ‖v‖ < δ →
      ‖Ψ (t,θ t+v) - Ψ (t,θ t) - parameterDerivative J θ t v‖ ≤ ε * ‖v‖ := by
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let b (p : E × T) : ℝ × E := (p.2,θ p.2)
  let a (p : E × T) : ℝ × E := (p.2,θ p.2 + p.1)
  have ctθ : Continuous (fun p : E × T => θ p.2) := hc.restrict.comp continuous_snd
  have ct : Continuous (fun p : E × T => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  have ca : Continuous a := ct.prodMk (ctθ.add continuous_fst)
  have cb : Continuous b := ct.prodMk ctθ
  have cj := graph_jacobian_continuous hc hJ
  have ev : ∀ᶠ v : E in 𝓝 0, ∀ t : T, t ∈ univ →
      ‖Ψ (t,θ t+v) - Ψ (t,θ t) - parameterDerivative J θ t v‖ ≤ ε * ‖v‖ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have sd := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (der t t.property) (hJ t t.property)
    have tm : Tendsto (fun p : E × T => (a p,b p)) (𝓝 (0,t)) (𝓝 ((t,θ t),(t,θ t))) := by
      simpa only [a,b,add_zero] using ((ca.prodMk cb).continuousAt (x := (0,t))).tendsto
    have rem := tm.eventually (sd.isLittleO.def (half_pos hε))
    have jclose := ((cj.comp continuous_snd).continuousAt (x := ((0 : E),t))).tendsto.eventually
      (Metric.ball_mem_nhds (J (t,θ t)) (half_pos hε))
    filter_upwards [rem,jclose] with p hp hj
    let d : ℝ × E := (0,p.1)
    have hsub : a p - b p = d := by ext <;> simp [a,b,d]
    have normd : ‖d‖ = ‖p.1‖ := by simp [d,Prod.norm_mk]
    change ‖Ψ (a p) - Ψ (b p) - J (t,θ t) (a p - b p)‖ ≤ ε/2 * ‖a p - b p‖ at hp
    rw [hsub,normd] at hp
    have hj' : ‖J (t,θ t) - J (p.2,θ p.2)‖ ≤ ε/2 := by
      simpa only [←dist_eq_norm,dist_comm] using hj.le
    have hjv := (J (t,θ t) - J (p.2,θ p.2)).le_opNorm d
    change ‖J (t,θ t) d - J (p.2,θ p.2) d‖ ≤ _ at hjv
    rw [normd] at hjv
    have hsum := norm_add_le (Ψ (a p) - Ψ (b p) - J (t,θ t) d) (J (t,θ t) d - J (p.2,θ p.2) d)
    change ‖Ψ (a p) - Ψ (b p) - J (p.2,θ p.2) d‖ ≤ ε * ‖p.1‖
    rw [show (Ψ (a p) - Ψ (b p) - J (t,θ t) d) + (J (t,θ t) d - J (p.2,θ p.2) d) =
      Ψ (a p) - Ψ (b p) - J (p.2,θ p.2) d by abel] at hsum
    linarith [mul_le_mul_of_nonneg_right hj' (norm_nonneg p.1)]
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp ev
  exact ⟨δ,hδ,fun t ht v hv => hh (by simpa using hv : dist v 0 < δ) ⟨t,ht⟩ (mem_univ _)⟩

/-- This is the uniform directional expansion in Condition Z(iii), written
with its epsilon and delta quantifiers to include all unit directions. -/
theorem unit_direction_expansion (hT : IsCompact T) (hc : ContinuousOn θ T)
    (der : ∀ t ∈ T, ∀ᶠ p in 𝓝 (t,θ t), HasFDerivAt Ψ (J p) p)
    (hJ : ∀ t ∈ T, ContinuousAt J (t,θ t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ T, ∀ s : ℝ, 0 < s → s < δ → ∀ v : E, ‖v‖ = 1 →
      ‖s⁻¹ • (Ψ (t,θ t+s • v) - Ψ (t,θ t)) - parameterDerivative J θ t v‖ < ε := by
  obtain ⟨δ,hδ,hh⟩ := uniform_increment hT hc der hJ (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro t ht s hs hsd v hv
  have hn : ‖s • v‖ = s := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hv]
  have h := hh t ht (s • v) (by rw [hn]; exact hsd)
  rw [hn,map_smul] at h
  have heq (x : F) : s⁻¹ • x - parameterDerivative J θ t v = s⁻¹ • (x - s • parameterDerivative J θ t v) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  have hh' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le
  calc
    _ ≤ s⁻¹ * (ε/2*s) := hh'
    _ = ε/2 := by field_simp
    _ < ε := half_lt_self hε

end DRSelection.ConditionZ
