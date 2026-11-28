import ExtremalQR.CompactCoefficients
import ExtremalQR.GumbelAuxiliary
open Filter Set
open scoped Topology
namespace ExtremalQR.TailQuantiles
open Classification Inversion RegressionTails
noncomputable section
variable {U : Type*} [TopologicalSpace U] [CompactSpace U] {e : Endpoint} {F G Q V : ℝ → ℝ}
    (D : Domain e F) (r : Reference e F)
    (qf : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut F p (Q p))
    (qg : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut G p (V p))
    (s m l : U → ℝ) (cs : Continuous s) (cm : Continuous m) (cl : Continuous l)
    (hs : ∀ u, 0 < s u) (hm : ∀ u, 0 < m u) (hl : ∀ u, 0 < l u)

include D r qf qg cs cm hs hm in
/-- Equations (9.9) and (9.10) are uniform in τ=sτ′ and m. Taking K=1
gives the comparison for tail-equivalent distributions. In (ii), G is
the conditional CDF at any fixed design point. -/
theorem compact_conditional_spacing {K : ℝ} (hk : 0 < K)
    (eqv : Tendsto (fun z => G z/F z) e.filter (𝓝 K)) (ne : ∀ u, m u ≠ 1) :
    let p := fun z u => s u*z
    TendstoUniformly (fun z u => (V (m u*p z u)-V (p z u))/(Q (m u*p z u/K)-Q (p z u/K)))
      (fun _ => (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  intro p
  apply uniform_of_moving _ _ continuous_const
  intro u
  have hp := moving_base s cs hs u
  have hmp := moving_base (fun u => m u*s u) (cm.mul cs) (fun u => mul_pos (hm u) (hs u)) u
  have hdiv := moving_base (fun u => s u/K) (cs.div_const K) (fun u => div_pos (hs u) hk) u
  have hmd := moving_base (fun u => (m u*s u)/K) ((cm.mul cs).div_const K)
    (fun u => div_pos (mul_pos (hm u) (hs u)) hk) u
  let C := D.atQuantile r hp (hp.eventually qf)
  have hM := cm.continuousAt.tendsto.comp (tendsto_snd (f := 𝓝[>] (0:ℝ)) (g := 𝓝 u))
  apply C.conditionalSpacingEquivalence hk (hm u) (ne u) hM (D.ratioAtQuantile r hp (hp.eventually qf) eqv)
    (hp.eventually qg)
  · simpa only [C,Domain.atQuantile,p,mul_assoc] using hmp.eventually qg
  · simpa only [C,Domain.atQuantile,p,div_mul_eq_mul_div] using hdiv.eventually qf
  · simpa only [C,Domain.atQuantile,p,div_mul_eq_mul_div,mul_assoc] using hmd.eventually qf

include r qf cs cm cl hs hm hl in
theorem compact_reference_spacing_ratio (ne : ∀ u, l u ≠ 1) :
    let p := fun z u => s u*z
    TendstoUniformly (fun z u => (Q (m u*p z u)-Q (p z u))/(Q (l u*p z u)-Q (p z u)))
      (fun u => (D.shape (Real.log (m u))-D.shape 0)/(D.shape (Real.log (l u))-D.shape 0)) (𝓝[>] (0:ℝ)) := by
  intro p
  apply uniform_of_moving
  · apply Continuous.div
    · exact (D.continuous.comp (cm.log (fun u => (hm u).ne'))).sub continuous_const
    · exact (D.continuous.comp (cl.log (fun u => (hl u).ne'))).sub continuous_const
    · exact fun u => sub_ne_zero.mpr (D.mono.injective.ne (Real.log_ne_zero_of_pos_of_ne_one (hl u) (ne u)))
  intro u
  have hp := moving_base s cs hs u
  let C := D.atQuantile r hp (hp.eventually qf)
  apply C.spacingRatio (hm u) (hl u) (ne u) (cm.continuousAt.tendsto.comp tendsto_snd) (cl.continuousAt.tendsto.comp tendsto_snd)
  · simpa only [C,Domain.atQuantile,p,mul_assoc] using (moving_base (fun u => m u*s u) (cm.mul cs) (fun u => mul_pos (hm u) (hs u)) u).eventually qf
  · simpa only [C,Domain.atQuantile,p,mul_assoc] using (moving_base (fun u => l u*s u) (cl.mul cs) (fun u => mul_pos (hl u) (hs u)) u).eventually qf

include r qf cs cm cl hs hm hl in
theorem compact_gumbel_iterated (a : ℝ → ℝ) (ha : ∀ᶠ z in e.filter, 0 < a z)
    (dom : ∀ t : ℝ, Tendsto (fun z => F (z+a z*t)/F z) e.filter (𝓝 (Real.exp t))) :
    let p := fun z u => s u*z
    TendstoUniformly (fun z u => (Q ((l u*m u)*p z u)-Q (l u*p z u))/a (Q (p z u)))
      (fun u => Real.log (m u)) (𝓝[>] (0:ℝ)) := by
  intro p
  apply uniform_of_moving _ _ (cm.log (fun u => (hm u).ne'))
  intro u
  have hp := moving_base s cs hs u
  let C := (Domain.gumbel a ha dom).atQuantile r hp (hp.eventually qf)
  have f (v : U → ℝ) (cv : Continuous v) (pv : ∀ u, 0 < v u) :
      Tendsto (fun z : ℝ × U => (Q (v z.2*p z.1 z.2)-Q (p z.1 z.2))/a (Q (p z.1 z.2)))
        ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝 (Real.log (v u))) := by
    have cut := (moving_base (fun u => v u*s u) (cv.mul cs) (fun u => mul_pos (pv u) (hs u)) u).eventually qf
    have h := C.multiple one_pos (pv u) C.selfRatio (cv.continuousAt.tendsto.comp tendsto_snd)
      (u := fun z => Q (v z.2*p z.1 z.2)) (by simpa only [C,Domain.atQuantile,p,mul_assoc] using cut)
    simpa [C,Domain.gumbel,Domain.atQuantile,p] using h
  exact Tails.gumbelIteratedSpacing _ _ _ _ _ _ _ (hl u) (hm u)
    (f (fun u => l u*m u) (cl.mul cm) (fun u => mul_pos (hl u) (hm u))) (f l cl hl)
end
end ExtremalQR.TailQuantiles
