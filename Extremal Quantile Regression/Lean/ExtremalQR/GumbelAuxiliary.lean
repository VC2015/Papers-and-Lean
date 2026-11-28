import ExtremalQR.TailQuantiles
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.TailQuantiles
open Classification
noncomputable section
/-- Integration interval in the canonical auxiliary function (3.1). -/
def tailInterval : Endpoint → ℝ → Set ℝ
  | .zero, z => Ioc 0 z
  | .negInf, z => Iic z

def tailIntegral (e : Endpoint) (F : ℝ → ℝ) (z : ℝ) := ∫ v in tailInterval e z, F v

def canonicalAux (e : Endpoint) (F : ℝ → ℝ) (z : ℝ) := tailIntegral e F z/F z

private theorem downward_eventually {e : Endpoint} {P : ℝ → Prop} (h : ∀ᶠ y in e.filter, P y) :
    ∀ᶠ z in e.filter, ∀ y ∈ tailInterval e z, P y := by
  cases e with
  | negInf =>
    obtain ⟨a,ha⟩ := eventually_atBot.mp h
    exact eventually_atBot.mpr ⟨a,fun z hz y hy => ha y (hy.trans hz)⟩
  | zero =>
    obtain ⟨a,ha,good⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
    apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
    exact ⟨a,ha,fun z hz y hy => good ⟨hy.1,hy.2.trans hz.2⟩⟩

/-- Tail equivalence transfers to the two actual integrals in (3.1).
Eventual finiteness of the first integral follows from positivity of the
paper's canonical scale. Domination gives finiteness of the second. -/
theorem tail_integral_equivalence {e : Endpoint} {F G : ℝ → ℝ} (r : Reference e F)
    (mG : Monotone G) (gpos : ∀ y, 0 ≤ G y) (pos : ∀ᶠ z in e.filter, 0 < canonicalAux e F z)
    {K : ℝ} (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K)) :
    Tendsto (fun z => tailIntegral e G z/tailIntegral e F z) e.filter (𝓝 K) := by
  have fp := (tendsto_nhdsWithin_iff.mp r.small).2
  have ip : ∀ᶠ z in e.filter, 0 < tailIntegral e F z :=
    (pos.and fp).mono fun z hz => (div_pos_iff_of_pos_right hz.2).mp hz.1
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have bands : ∀ᶠ z in e.filter, (K-ε/2)*F z ≤ G z ∧ G z ≤ (K+ε/2)*F z := by
    filter_upwards [Metric.tendsto_nhds.mp eqv (ε/2) (half_pos he),fp] with z hz hf
    rw [Real.dist_eq,abs_lt] at hz
    exact ⟨((le_div_iff₀ hf).mp (by linarith [hz.1])),((div_le_iff₀ hf).mp (by linarith [hz.2]))⟩
  filter_upwards [downward_eventually bands,ip] with z h hz
  let S := tailInterval e z
  have ms : MeasurableSet S := by cases e <;> simp [S,tailInterval]
  have intF : IntegrableOn F S := Integrable.of_integral_ne_zero hz.ne'
  have upper := intF.const_mul (K+ε/2)
  have intG : IntegrableOn G S := upper.mono' mG.measurable.aestronglyMeasurable
    ((ae_restrict_iff' ms).mpr (ae_of_all _ fun y hy => by simpa [Real.norm_eq_abs,abs_of_nonneg (gpos y)] using (h y hy).2))
  have low := setIntegral_mono_on (intF.const_mul (K-ε/2)) intG ms (fun y hy => (h y hy).1)
  have high := setIntegral_mono_on intG upper ms (fun y hy => (h y hy).2)
  simp only [integral_const_mul] at low high
  have lb : K-ε/2 ≤ tailIntegral e G z/tailIntegral e F z := (le_div_iff₀ hz).mpr low
  have ub : tailIntegral e G z/tailIntegral e F z ≤ K+ε/2 := (div_le_iff₀ hz).mpr high
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem canonical_aux_equivalence {e : Endpoint} {F G : ℝ → ℝ} (r : Reference e F)
    (mG : Monotone G) (gpos : ∀ y, 0 ≤ G y) (pos : ∀ᶠ z in e.filter, 0 < canonicalAux e F z)
    {K : ℝ} (hK : 0 < K) (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K)) :
    Tendsto (fun z => canonicalAux e G z/canonicalAux e F z) e.filter (𝓝 1) := by
  have h := (tail_integral_equivalence r mG gpos pos eqv).div eqv hK.ne'
  rw [div_self hK.ne'] at h
  exact h.congr fun z => by simp only [Pi.div_apply,canonicalAux,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

/-- Transfer of the Gumbel domain using the second CDF's own canonical
scale. Fixed shifts on either side of the requested shift sandwich the
moving threshold, including at a negative shift. -/
theorem gumbel_domain_canonical {e : Endpoint} {F G : ℝ → ℝ} (r : Reference e F)
    (mG : Monotone G) (gpos : ∀ y, 0 ≤ G y) (pos : ∀ᶠ z in e.filter, 0 < canonicalAux e F z)
    {K : ℝ} (hK : 0 < K) (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K))
    (dom : ∀ s : ℝ, Tendsto (fun z => F (z+canonicalAux e F z*s)/F z) e.filter (𝓝 (Real.exp s))) :
    ∀ s : ℝ, Tendsto (fun z => G (z+canonicalAux e G z*s)/G z) e.filter (𝓝 (Real.exp s)) := by
  intro s
  have ratio := canonical_aux_equivalence r mG gpos pos hK eqv
  have shift := ratio.mul_const s
  rw [one_mul] at shift
  have test (t : ℝ) := Domain.transferTailTest r (fun z => z+canonicalAux e F z*t) (Real.exp_pos t) hK eqv (dom t)
  have gp : ∀ᶠ z in e.filter, 0 < G z :=
    ((eqv.eventually_const_lt hK).and (tendsto_nhdsWithin_iff.mp r.small).2).mono
      fun z h => (div_pos_iff_of_pos_right h.2).mp h.1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t,ht,hat⟩ : ∃ t : ℝ, t < s ∧ a < Real.exp t := by
      have ev := (Real.continuous_exp.tendsto s).eventually_const_lt ha
      exact ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio s))).exists.imp fun t h => ⟨h.2,h.1⟩
    filter_upwards [(shift.eventually_const_lt ht),(test t).eventually_const_lt hat,pos,gp] with z h gt hp hg
    apply gt.trans_le
    apply div_le_div_of_nonneg_right _ hg.le
    apply mG
    apply add_le_add_left
    have hh := (le_div_iff₀ hp).mp (show t ≤ canonicalAux e G z*s/canonicalAux e F z by
      simpa only [div_mul_eq_mul_div] using h.le)
    linarith
  · intro a ha
    obtain ⟨t,ht,hat⟩ : ∃ t : ℝ, s < t ∧ Real.exp t < a := by
      have ev := (Real.continuous_exp.tendsto s).eventually_lt_const ha
      exact ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi s))).exists.imp fun t h => ⟨h.2,h.1⟩
    filter_upwards [(shift.eventually_lt_const ht),(test t).eventually_lt_const hat,pos,gp] with z h gt hp hg
    apply lt_of_le_of_lt _ gt
    apply div_le_div_of_nonneg_right _ hg.le
    apply mG
    apply add_le_add_left
    have hh := (div_le_iff₀ hp).mp (show canonicalAux e G z*s/canonicalAux e F z ≤ t by
      simpa only [div_mul_eq_mul_div] using h.le)
    linarith
end
end ExtremalQR.TailQuantiles
