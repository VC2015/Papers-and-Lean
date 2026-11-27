import BLCompactNeighborhood

open Set Filter MeasureTheory DRSelection.Bootstrap
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.HadamardDelta

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F}

/-- Uniform moving-base linearization requires only that the limiting base
direction and its sum with the bootstrap direction belong to the tangent set. -/
theorem bootstrap_uniform_pair (hF : HasTangentialDeriv f D T x L) {K H : Set E}
    (hK : IsCompact K) (hH : IsCompact H) (hKT : K ⊆ T) (sum : ∀ k ∈ K, ∀ h ∈ H, k+h ∈ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s w z, 0 < s → s < δ → x+s • w ∈ D → (x+s • w)+s • z ∈ D →
      w ∈ Metric.thickening δ K → z ∈ Metric.thickening δ H →
      ‖change f (x+s • w) s z-L z‖ < ε := by
  let A := (fun p : E × E => p.1+p.2) '' (K ×ˢ H)
  have hA : IsCompact A := (hK.prod hH).image (continuous_fst.add continuous_snd)
  have hAT : A ⊆ T := by
    rintro _ ⟨⟨k,h⟩,⟨hk,hh⟩,rfl⟩
    exact sum k hk h hh
  obtain ⟨r,hr,bound⟩ := bootstrap_uniform_near_compact hF (hK.union hA) (union_subset hKT hAT) hε
  refine ⟨r/2,half_pos hr,?_⟩
  intro s w z hs hsr hd hdz hnear hnearz
  obtain ⟨k,hk,hkw⟩ := Metric.mem_thickening_iff.mp hnear
  obtain ⟨h,hh,hhz⟩ := Metric.mem_thickening_iff.mp hnearz
  apply bound s w z hs (hsr.trans (half_lt_self hr)) hd hdz
  · exact ⟨k,Or.inl hk,(dist_comm k w ▸ hkw).trans (half_lt_self hr)⟩
  · refine ⟨k+h,Or.inr ⟨(k,h),⟨hk,hh⟩,rfl⟩,?_⟩
    rw [dist_comm]
    exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add hkw hhz).trans_le (add_halves r).le)

variable [MeasurableSpace E] [BorelSpace E]
    {A W : ℕ → Type*} [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSpace (W n)]
    (P : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ∀ n, Measure (W n)) [∀ n, IsProbabilityMeasure (Q n)]
    (base : ∀ n, A n → E) (B : ∀ n, A n → W n → E)
    (μ ν : ProbabilityMeasure E) {t : ℕ → ℝ}

/-- The base can be nonmeasurable as a data process. Its ordinary HJ limit
and the conditional bounded-Lipschitz limit of the increment control the two
compact tangent neighborhoods separately. The data may determine the entire
conditional increment. -/
theorem hj_conditional_remainder
    (hF : HasTangentialDeriv f D T x L) (addT : ∀ u ∈ T, ∀ v ∈ T, u+v ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (positive : ∀ᶠ n in atTop, 0 < t n)
    (dataHJ : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun d => g (base n d)))
      atTop (𝓝 (∫ z, g z ∂(μ : Measure E))))
    (tμ : TightIn μ T) (tν : TightIn ν T)
    (mB : ∀ n d, AEMeasurable (B n d) (Q n))
    (boot : VanishesInOuterProbability P (fun n d => lawGap (Q n) (B n d) (ν : Measure E)))
    (dom : Tendsto (fun n => (P n).real {d | x+t n • base n d ∉ D}) atTop (𝓝 0))
    (domB : VanishesInOuterProbability P (fun n d => (Q n).real
        {w | (x+t n • base n d)+t n • B n d w ∉ D})) :
    ∀ ε > 0, VanishesInOuterProbability P (fun n d => (Q n).real
      {w | ε < dist (change f (x+t n • base n d) (t n) (B n d w)) (L (B n d w))}) := by
  intro ε hε α hα
  apply Metric.tendsto_nhds.mpr
  intro β hβ
  have b4 : 0 < β/4 := by linarith
  have a4 : 0 < α/4 := by linarith
  obtain ⟨K,hK,kt,mK⟩ := tμ (ENNReal.ofReal (β/4)) (ENNReal.ofReal_pos.mpr b4)
  obtain ⟨H,hH,th,mH⟩ := tν (ENNReal.ofReal (α/4)) (ENNReal.ofReal_pos.mpr a4)
  obtain ⟨δ,hδ,small⟩ := bootstrap_uniform_pair hF hK hH kt
    (fun k hk h hh => addT _ (kt hk) _ (th hh)) hε
  let c := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  let U := (Metric.thickening δ K)ᶜ
  have hU : IsClosed U := Metric.isOpen_thickening.isClosed_compl
  have pm := OuterWeak.hj_limsup_closed (fun n => ⟨P n,inferInstance⟩) base μ dataHJ hU
  have incl : U ⊆ Kᶜ := compl_subset_compl.mpr (Metric.self_subset_thickening hδ K)
  have hb := eventually_lt_of_limsup_lt (pm.trans_lt ((measure_mono incl).trans_lt mK))
  have hdata : ∀ᶠ n in atTop, (P n).real ((base n) ⁻¹' U) < β/4 := by
    filter_upwards [hb] with n hn
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  have mH' : (ν : Measure E).real Hᶜ ≤ α/4 := ENNReal.toReal_le_of_le_ofReal a4.le mH.le
  filter_upwards [hdata,dom.eventually_lt_const b4,(boot (c*(α/4)) (mul_pos hc a4)).eventually_lt_const b4,
    (domB (α/4) a4).eventually_lt_const b4,positive,ht.eventually_lt_const hδ]
    with n hbase hdom hgap hpert pos near
  let bad := fun d (w : W n) => ε < dist (change f (x+t n • base n d) (t n) (B n d w)) (L (B n d w))
  let D₀ := {d | x+t n • base n d ∉ D}
  let D₁ := fun d => {w | (x+t n • base n d)+t n • B n d w ∉ D}
  let G := {d | c*(α/4) < lawGap (Q n) (B n d) (ν : Measure E)}
  let Z := {d | α/4 < (Q n).real (D₁ d)}
  have event : {d | α < (Q n).real {w | bad d w}} ⊆ (((base n) ⁻¹' U) ∪ D₀) ∪ (G ∪ Z) := by
    intro d hd
    by_contra h
    have nb : base n d ∈ Metric.thickening δ K := by
      by_contra hbad; exact h (Or.inl (Or.inl hbad))
    have admiss : x+t n • base n d ∈ D := by
      by_contra hbad; exact h (Or.inl (Or.inr hbad))
    have good : lawGap (Q n) (B n d) (ν : Measure E) ≤ c*(α/4) := le_of_not_gt fun hbad => h (Or.inr (Or.inl hbad))
    have valid : (Q n).real (D₁ d) ≤ α/4 := le_of_not_gt fun hbad => h (Or.inr (Or.inr hbad))
    have secBad : {w | bad d w} ⊆ {w | B n d w ∉ Metric.thickening δ H} ∪ D₁ d := by
      intro w hw
      by_contra he
      have bh : B n d w ∈ Metric.thickening δ H := by by_contra h; exact he (Or.inl h)
      have pd : (x+t n • base n d)+t n • B n d w ∈ D := by by_contra h; exact he (Or.inr h)
      have lim := small _ _ _ pos near admiss pd nb bh
      change ε < dist _ _ at hw
      rw [dist_eq_norm] at hw
      exact (not_lt_of_ge hw.le) lim
    have clip := bl_neighborhood_bound (Q n) (B n d) (mB n d) (ν : Measure E) hH.isClosed hδ
    change c*_ ≤ c*_+_ at clip
    have htail : (Q n).real {w | B n d w ∉ Metric.thickening δ H} ≤ α/2 := by
      apply (le_of_mul_le_mul_left _ hc)
      calc
        c*_ ≤ _ := clip
        _ ≤ c*(α/4)+c*(α/4) := add_le_add (mul_le_mul_of_nonneg_left mH' hc.le) good
        _ = _ := by ring
    have hsec := (measureReal_mono (μ:=Q n) secBad).trans ((measureReal_union_le _ _).trans (add_le_add htail valid))
    change α < (Q n).real {w | bad d w} at hd
    linarith
  have hsum := (measureReal_mono (μ:=P n) event).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  apply hsum.trans_lt
  change (P n).real D₀ < β/4 at hdom
  change (P n).real G < β/4 at hgap
  change (P n).real Z < β/4 at hpert
  linarith

variable [MeasurableSpace F] [BorelSpace F]

/-- Pushing forward the conditional bootstrap law through the derivative
gives the limit of the actual moving-base bootstrap change. Only sections in
the multiplier variable need be measurable. -/
theorem hj_conditional_delta_method
    (hF : HasTangentialDeriv f D T x L) (addT : ∀ u ∈ T, ∀ v ∈ T, u+v ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (positive : ∀ᶠ n in atTop, 0 < t n)
    (dataHJ : ∀ g : E →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (P n) (fun d => g (base n d)))
      atTop (𝓝 (∫ z, g z ∂(μ : Measure E))))
    (tμ : TightIn μ T) (tν : TightIn ν T)
    (mB : ∀ n d, AEMeasurable (B n d) (Q n))
    (boot : VanishesInOuterProbability P (fun n d => lawGap (Q n) (B n d) (ν : Measure E)))
    (dom : Tendsto (fun n => (P n).real {d | x+t n • base n d ∉ D}) atTop (𝓝 0))
    (domB : VanishesInOuterProbability P (fun n d => (Q n).real
        {w | (x+t n • base n d)+t n • B n d w ∉ D}))
    (mY : ∀ n d, AEMeasurable (fun w => change f (x+t n • base n d) (t n) (B n d w)) (Q n)) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n)
      (fun w => change f (x+t n • base n d) (t n) (B n d w)) ((ν : Measure E).map L)) :=
  conditional_delta_transfer P Q (ν : Measure E) L B _ mB mY boot
    (hj_conditional_remainder P Q base B μ ν hF addT ht positive dataHJ tμ tν mB boot dom domB)

end DRSelection.HadamardDelta
