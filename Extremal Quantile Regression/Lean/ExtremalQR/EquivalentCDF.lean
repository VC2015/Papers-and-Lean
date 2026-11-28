import ExtremalQR.GumbelAuxiliary
import ExtremalQR.CompactCoefficients
open Filter Set
open scoped Topology
namespace ExtremalQR.TailQuantiles
open Classification Inversion RegressionTails
noncomputable section
variable {e : Endpoint} {F G Q : ℝ → ℝ} (r : Reference e F)
include r in
/-- A tail-equivalent CDF has the same lower endpoint, including when the
comparison at a finite endpoint is only from the right. -/
theorem equivalent_cdf_reference (mono : Monotone G) {K : ℝ} (hk : 0 < K)
    (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K)) : Reference e G := by
  have fp := (tendsto_nhdsWithin_iff.mp r.small).2
  have gp : ∀ᶠ z in e.filter, 0 < G z := ((eqv.eventually_const_lt hk).and fp).mono
    fun z h => (div_pos_iff_of_pos_right h.2).mp h.1
  have gz : Tendsto G e.filter (𝓝 0) := by
    have h := eqv.mul r.vanishes
    rw [mul_zero] at h
    exact h.congr' (fp.mono fun z h => div_mul_cancel₀ _ h.ne')
  refine ⟨mono,?_,gz⟩
  intro y
  cases e with
  | negInf =>
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    obtain ⟨z,hz,hzy⟩ := (gp.and (eventually_le_atBot y)).exists
    exact hz.trans_le (mono hzy)
  | zero =>
    change 0 < G y ↔ 0 < y
    constructor
    · intro h
      by_contra! hy
      obtain ⟨z,hz,hz'⟩ := ((gz.eventually_lt_const h).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
      exact (not_le_of_gt hz) (mono (hy.trans hz'.le))
    · intro hy
      obtain ⟨z,hz,hzy⟩ := (gp.and (nhdsWithin_le_nhds (Iio_mem_nhds hy))).exists
      exact hz.trans_le (mono hzy.le)

include r in
theorem equivalent_power_cdf {ξ K : ℝ} (hk : 0 < K) (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K))
    (dom : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z)/F z) e.filter (𝓝 (v ^ (-1/ξ)))) :
    ∀ v : ℝ, 0 < v → Tendsto (fun z => G (v*z)/G z) e.filter (𝓝 (v ^ (-1/ξ))) :=
  fun v hv => Domain.transferTailTest r (fun z => v*z) (Real.rpow_pos_of_pos hv _) hk eqv (dom v hv)

variable {U : Type*} [TopologicalSpace U] [CompactSpace U]
    (s m : U → ℝ) (cs : Continuous s) (cm : Continuous m) (hs : ∀ u, 0 < s u) (hm : ∀ u, 0 < m u)
    (qf : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut F p (Q p))
include r cs hs qf in
theorem compact_inverse_level (D : Domain e F) :
    TendstoUniformly (fun z u => F (Q (s u*z))/(s u*z)) (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply uniform_of_moving _ _ continuous_const
  intro u
  have hp := moving_base s cs hs u
  exact (D.atQuantile r hp (hp.eventually qf)).level

include r cs cm hs hm qf in
theorem compact_inverse_gumbel (a : ℝ → ℝ) (ha : ∀ᶠ z in e.filter, 0 < a z)
    (dom : ∀ t : ℝ, Tendsto (fun z => F (z+a z*t)/F z) e.filter (𝓝 (Real.exp t))) :
    TendstoUniformly (fun z u => Q (m u*(s u*z))/Q (s u*z)) (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply uniform_of_moving _ _ continuous_const
  intro u
  have hp := moving_base s cs hs u
  have mp := moving_base (fun u => m u*s u) (cm.mul cs) (fun u => mul_pos (hm u) (hs u)) u
  have self : Tendsto (fun z => F z/F z) e.filter (𝓝 1) := tendsto_const_nhds.congr'
    ((tendsto_nhdsWithin_iff.mp r.small).2.mono fun z h => (div_self h.ne').symm)
  exact Domain.gumbelQuantileRatio r hp (hp.eventually qf) one_pos (hm u) self ha dom
    (cm.continuousAt.tendsto.comp tendsto_snd) (by simpa only [mul_assoc] using mp.eventually qf)

include r cs cm hs hm qf in
theorem compact_inverse_power (ξ t : ℝ) (types : (t = 1 ∧ ξ < 0) ∨ (t = -1 ∧ 0 < ξ))
    (sign : ∀ᶠ z in e.filter, 0 < t*z)
    (dom : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z)/F z) e.filter (𝓝 (v ^ (-1/ξ)))) :
    TendstoUniformly (fun z u => Q (m u*(s u*z))/Q (s u*z)) (fun u => (m u)^(-ξ)) (𝓝[>] (0:ℝ)) := by
  apply uniform_of_moving _ _ (cm.rpow_const (fun u => Or.inl (hm u).ne'))
  intro u
  have hp := moving_base s cs hs u
  have mp := moving_base (fun u => m u*s u) (cm.mul cs) (fun u => mul_pos (hm u) (hs u)) u
  have qt := quantileToEndpoint r hp (hp.eventually qf)
  have fp := (tendsto_nhdsWithin_iff.mp r.small).2
  have self : Tendsto (fun z => F z/F z) e.filter (𝓝 1) := tendsto_const_nhds.congr'
    (fp.mono fun z h => (div_self h.ne').symm)
  have h := powerAtMultiple (F := F) (G := F) (q := fun z : ℝ × U => Q (s z.2*z.1)) (hm u) one_pos (cm.continuousAt.tendsto.comp tendsto_snd) types
    (tendsto_nhdsWithin_iff.mp hp).2 (qt.eventually fp) (qt.eventually sign) (hp.eventually qf)
    (u := fun z : ℝ × U => Q (m z.2*(s z.2*z.1))) (by simpa only [mul_assoc] using mp.eventually qf)
    (fun v hv => (dom v hv).comp qt) (fun v hv => self.comp ((r.test (Real.rpow_pos_of_pos hv _) (dom v hv)).comp qt))
  simpa [one_div,Real.inv_rpow (hm u).le,Real.rpow_neg (hm u).le] using h
end
end ExtremalQR.TailQuantiles
