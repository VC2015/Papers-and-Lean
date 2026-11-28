import ExtremalQR.EquivalentCDF
import ExtremalQR.UniformTailQuantiles
open Filter Set
open scoped Topology
namespace ExtremalQR.TailQuantiles
open Classification Inversion RegressionTails
noncomputable section
variable {U : Type*} [TopologicalSpace U] [CompactSpace U] {e : Endpoint} {F G Q V : ℝ → ℝ}
    (r : Reference e F) (mono : Monotone G) (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 1))
    (qf : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut F p (Q p))
    (qg : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut G p (V p))
    (s m : U → ℝ) (cs : Continuous s) (cm : Continuous m) (hs : ∀ u, 0 < s u) (hm : ∀ u, 0 < m u)
    (ne : ∀ u, m u ≠ 1)

def InverseLimits (F Q : ℝ → ℝ) (s m v : U → ℝ) : Prop :=
  TendstoUniformly (fun z u => F (Q (s u*z))/(s u*z)) (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) ∧
  TendstoUniformly (fun z u => Q (m u*(s u*z))/Q (s u*z)) v (𝓝[>] (0:ℝ))

include eqv qf qg cs cm hs hm ne in
private theorem equal_spacings (D : Domain e G) (rg : Reference e G) :
    TendstoUniformly (fun z u => (Q (m u*(s u*z))-Q (s u*z))/(V (m u*(s u*z))-V (s u*z)))
      (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  have rev := eqv.inv₀ one_ne_zero
  simp only [inv_one] at rev
  have rev' : Tendsto (fun z => F z/G z) e.filter (𝓝 1) := rev.congr fun z => by simp
  simpa using compact_conditional_spacing D rg qg qf s m cs cm hs hm one_pos rev' ne

include r mono eqv qf qg cs cm hs hm ne in
/-- Lemma 9.2(i), including both inverse CDFs and their spacings. Each CDF
uses its own canonical auxiliary integral at its lower endpoint. -/
theorem lemma_9_2_i_gumbel (gpos : ∀ y, 0 ≤ G y) (pos : ∀ᶠ z in e.filter, 0 < canonicalAux e F z)
    (dom : ∀ t : ℝ, Tendsto (fun z => F (z+canonicalAux e F z*t)/F z) e.filter (𝓝 (Real.exp t))) :
    (∀ t : ℝ, Tendsto (fun z => G (z+canonicalAux e G z*t)/G z) e.filter (𝓝 (Real.exp t))) ∧
    InverseLimits F Q s m (fun _ => 1) ∧ InverseLimits G V s m (fun _ => 1) ∧
    TendstoUniformly (fun z u => (Q (m u*(s u*z))-Q (s u*z))/(V (m u*(s u*z))-V (s u*z)))
      (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  have rg := equivalent_cdf_reference r mono one_pos eqv
  have dom' := gumbel_domain_canonical r mono gpos pos one_pos eqv dom
  have rat := canonical_aux_equivalence r mono gpos pos one_pos eqv
  have pos' : ∀ᶠ z in e.filter, 0 < canonicalAux e G z := ((rat.eventually_const_lt one_pos).and pos).mono fun z h =>
    (div_pos_iff_of_pos_right h.2).mp h.1
  let D := Domain.gumbel _ pos dom
  let D' := Domain.gumbel _ pos' dom'
  exact ⟨dom',⟨compact_inverse_level r s cs hs qf D,compact_inverse_gumbel r s m cs cm hs hm qf _ pos dom⟩,
    ⟨compact_inverse_level rg s cs hs qg D',compact_inverse_gumbel rg s m cs cm hs hm qg _ pos' dom'⟩,
    equal_spacings eqv qf qg s m cs cm hs hm ne D' rg⟩

include r mono eqv qf qg cs cm hs hm ne in
theorem lemma_9_2_i_power (ξ t : ℝ) (types : (t = 1 ∧ ξ < 0) ∨ (t = -1 ∧ 0 < ξ))
    (sign : ∀ᶠ z in e.filter, 0 < t*z)
    (dom : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z)/F z) e.filter (𝓝 (v ^ (-1/ξ)))) :
    (∀ v : ℝ, 0 < v → Tendsto (fun z => G (v*z)/G z) e.filter (𝓝 (v ^ (-1/ξ)))) ∧
    InverseLimits F Q s m (fun u => (m u)^(-ξ)) ∧ InverseLimits G V s m (fun u => (m u)^(-ξ)) ∧
    TendstoUniformly (fun z u => (Q (m u*(s u*z))-Q (s u*z))/(V (m u*(s u*z))-V (s u*z)))
      (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  have rg := equivalent_cdf_reference r mono one_pos eqv
  have dom' := equivalent_power_cdf r one_pos eqv dom
  let D := Domain.power ξ t types sign dom
  let D' := Domain.power ξ t types sign dom'
  exact ⟨dom',⟨compact_inverse_level r s cs hs qf D,compact_inverse_power r s m cs cm hs hm qf ξ t types sign dom⟩,
    ⟨compact_inverse_level rg s cs hs qg D',compact_inverse_power rg s m cs cm hs hm qg ξ t types sign dom'⟩,
    equal_spacings eqv qf qg s m cs cm hs hm ne D' rg⟩
end
end ExtremalQR.TailQuantiles
