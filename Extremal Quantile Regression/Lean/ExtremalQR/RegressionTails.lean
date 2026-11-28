import ExtremalQR.TailQuantiles
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Regression quantiles and spacings under R1 and R2

Fix a baseline probability `p` tending to zero. The CDF tests determine the
conditional quantile at `m p`, and linearity then gives a common coefficient
limit and convergence uniform in the covariates. We allow `m` to vary along
the filter. This covers both fixed multipliers and sequences converging to
any admissible multiplier in Lemma 9.1.
-/

open Filter Set
open scoped Topology
namespace ExtremalQR.RegressionTails
open ExtremalQR.Classification ExtremalQR.Inversion ExtremalQR.Tails ExtremalQR.TailQuantiles

variable {I X : Type*} {L : Filter I} {d : ℕ} {row : X → Fin d → ℝ}
    {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ} {K : X → ℝ}
    {μ : X} {b : ℝ → Fin d → ℝ} {p M : I → ℝ} {Q : ℝ → ℝ} {m : ℝ}

private theorem multipliedLevel (hp : Tendsto p L (𝓝[>] (0 : ℝ)))
    (hM : Tendsto M L (𝓝 m)) (hm : 0 < m) :
    Tendsto (fun i => M i * p i) L (𝓝[>] (0 : ℝ)) := by
  obtain ⟨hz,hp'⟩ := tendsto_nhdsWithin_iff.mp hp
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hM.mul hz,
    (hM.eventually_const_lt hm |>.and hp').mono (fun _ h => mul_pos h.1 h.2)⟩

/-- Conditional residual quantiles at an arbitrary multiple of the baseline
level. R1 supplies tail equivalence and linear quantiles. The scalar conclusion
also holds for any sequence of multipliers converging to `m > 0`. -/
theorem regressionQuantile (D : Domain e F) (model : Model (designMap row) e F G K μ b)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) (x : X) :
    Tendsto (fun i => (designMap row (b (M i*p i)) x - D.center (Q (p i))) /
      D.scale (Q (p i))) L (𝓝 (D.shape (Real.log m - Real.log (K x)))) := by
  have hcut : ∀ᶠ i in L, QuantileCut F (p i) (Q (p i)) := hp.eventually hQ
  let C := D.atQuantile model.reference hp hcut
  have hcond : C.TailRatio (G x) (K x) := D.ratioAtQuantile model.reference hp hcut (model.equivalence x)
  have hu := (multipliedLevel hp hM hm).eventually (model.linearQuantile x)
  exact C.multiple (model.positive x) hm hcond hM hu

/-- At level `1/T` the coefficient conclusion gives the centering constants
of Lemma 9.1(ii). For an arbitrary baseline level it also gives the normalized
slope limit. The normalization uses the actual reference quantile and the
domain's scale. -/
theorem regressionCoefficients [L.NeBot]
    (D : Domain e F) (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (one : Fin d → ℝ) (intercept : ∀ x, designMap row one x = 1)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) :
    ∃ c : Fin d → ℝ, (∀ x, designMap row c x = D.shape (Real.log m - Real.log (K x))) ∧
      Tendsto (fun i => (D.scale (Q (p i)))⁻¹ •
        (b (M i*p i) - D.center (Q (p i)) • one)) L (𝓝 c) ∧
      TendstoUniformly (fun i x => (designMap row (b (M i*p i)) x - D.center (Q (p i))) /
        D.scale (Q (p i))) (fun x => D.shape (Real.log m - Real.log (K x))) L :=
  centeredCoefficientLimit row rank B bound one intercept L _ _ _ _
    (regressionQuantile D model hp hM hm hQ)

/-- A reference quantile spacing is obtained from two normalized reference
quantiles. The tail-equivalence constant at the reference design is one. -/
theorem referenceSpacing (D : Domain e F) (r : Reference e F)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) :
    Tendsto (fun i => (Q (M i*p i)-Q (p i)) / D.scale (Q (p i))) L
      (𝓝 (D.shape (Real.log m)-D.shape 0)) := by
  have hcut : ∀ᶠ i in L, QuantileCut F (p i) (Q (p i)) := hp.eventually hQ
  let C := D.atQuantile r hp hcut
  have hu := (multipliedLevel hp hM hm).eventually hQ
  have hu' : Tendsto (fun i => (Q (M i*p i)-D.center (Q (p i)))/D.scale (Q (p i))) L
      (𝓝 (D.shape (Real.log m))) := by
    simpa [C, Domain.atQuantile] using C.multiple zero_lt_one hm C.selfRatio hM hu
  have hq' : Tendsto (fun i => (Q (p i)-D.center (Q (p i)))/D.scale (Q (p i))) L (𝓝 (D.shape 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [C.scale_pos] with i hi
    change 0 < D.scale (Q (p i)) at hi
    have he := D.at_zero (Q (p i))
    exact (eq_div_iff hi.ne').mpr (by linarith [mul_comm (D.scale (Q (p i))) (D.shape 0)])
  exact (hu'.sub hq').congr (fun i => by ring)

/-- Relative to the reference spacing, the covariate deviation and the
conditional spacing have the limits in Lemma 9.1(iv) and (v), respectively.
The displayed shape covers the logarithmic and the two power domains. -/
theorem covariateAndSpacing (D : Domain e F) (model : Model (designMap row) e F G K μ b)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m) (hm1 : m ≠ 1)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) (x : X) :
    let Δ := fun i => Q (M i*p i) - Q (p i)
    let den := D.shape (Real.log m)-D.shape 0
    Tendsto (fun i => (designMap row (b (p i)) x-Q (p i))/Δ i) L
      (𝓝 ((D.shape (-Real.log (K x))-D.shape 0)/den)) ∧
    Tendsto (fun i => designMap row (b (M i*p i) - b (p i)) x / Δ i) L
      (𝓝 ((D.shape (Real.log m - Real.log (K x))-D.shape (-Real.log (K x)))/den)) := by
  dsimp only
  have hcut : ∀ᶠ i in L, QuantileCut F (p i) (Q (p i)) := hp.eventually hQ
  let C := D.atQuantile model.reference hp hcut
  have ha : ∀ᶠ i in L, D.scale (Q (p i)) ≠ 0 := (C.scale_pos).mono (fun _ hi => hi.ne')
  have den := referenceSpacing D model.reference hp hM hm hQ
  have hd := sub_ne_zero.mpr (D.mono.injective.ne (Real.log_ne_zero_of_pos_of_ne_one hm hm1))
  have hx := regressionQuantile D model hp hM hm hQ x
  have hbase : Tendsto (fun i => (designMap row (b (p i)) x-D.center (Q (p i)))/D.scale (Q (p i)))
      L (𝓝 (D.shape (-Real.log (K x)))) := by
    simpa using regressionQuantile D model hp (tendsto_const_nhds (x := (1:ℝ))) zero_lt_one hQ x
  have hq' : Tendsto (fun i => (Q (p i)-D.center (Q (p i)))/D.scale (Q (p i))) L (𝓝 (D.shape 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ha] with i hi
    have he := D.at_zero (Q (p i))
    exact (eq_div_iff hi).mpr (by linarith [mul_comm (D.scale (Q (p i))) (D.shape 0)])
  constructor
  · exact ratioOfNormalized L _ _ _ ha ((hbase.sub hq').congr (fun i => by ring)) den hd
  · apply ratioOfNormalized L _ _ _ ha _ den hd
    exact (hx.sub hbase).congr (fun i => by simp only [map_sub, Pi.sub_apply]; ring)

/-- The coefficient limit and uniformity in the covariate in Lemma 9.1(iii)
and (iv). The intercept coordinate is removed by subtracting the reference
quantile from the fitted function. -/
theorem centeredSlopes [L.NeBot] (D : Domain e F) (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (one : Fin d → ℝ) (intercept : ∀ x, designMap row one x = 1)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m) (hm1 : m ≠ 1)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) :
    let Δ := fun i => Q (M i*p i)-Q (p i)
    let f := fun x => (D.shape (-Real.log (K x))-D.shape 0)/(D.shape (Real.log m)-D.shape 0)
    ∃ c : Fin d → ℝ, (∀ x, designMap row c x = f x) ∧
      Tendsto (fun i => (Δ i)⁻¹ • (b (p i)-Q (p i) • one)) L (𝓝 c) ∧
      TendstoUniformly (fun i x => (designMap row (b (p i)) x-Q (p i))/Δ i) f L :=
  centeredCoefficientLimit row rank B bound one intercept L _ _ _ _
    (fun x => (covariateAndSpacing D model hp hM hm hm1 hQ x).1)

/-- Uniformity over the covariates in Lemma 9.1(v). -/
theorem uniformSpacings [L.NeBot] (D : Domain e F) (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m) (hm1 : m ≠ 1)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) :
    TendstoUniformly (fun i x => designMap row (b (M i*p i)-b (p i)) x /
      (Q (M i*p i)-Q (p i)))
      (fun x => (D.shape (Real.log m - Real.log (K x))-D.shape (-Real.log (K x)))/
        (D.shape (Real.log m)-D.shape 0)) L := by
  let g := fun i => (Q (M i*p i)-Q (p i))⁻¹ • (b (M i*p i)-b (p i))
  let f := fun x => (D.shape (Real.log m - Real.log (K x))-D.shape (-Real.log (K x)))/
    (D.shape (Real.log m)-D.shape 0)
  have hg (i : I) (x : X) : designMap row (g i) x =
      designMap row (b (M i*p i)-b (p i)) x/(Q (M i*p i)-Q (p i)) := by
    simp [g,map_smul,div_eq_inv_mul]
  have h (x : X) : Tendsto (fun i => designMap row (g i) x) L (𝓝 (f x)) := by
    simpa only [hg] using (covariateAndSpacing D model hp hM hm hm1 hQ x).2
  obtain ⟨c,hc,hg'⟩ := coefficientLimit (designMap row) rank L g f h
  simpa only [show (fun i => designMap row (g i)) = _ from funext₂ hg,
    show designMap row c = f from funext hc] using uniformDesignLimit row B bound L g c hg'

/-- Translating both test indices rescales their spacing by a common
nonzero factor. The identity and power shapes have this property. -/
def SpacingShift (shape : ℝ → ℝ) : Prop := ∀ z, ∃ c : ℝ, c ≠ 0 ∧
  ∀ u, shape (u-z) - shape (-z) = c * (shape u - shape 0)

theorem gumbelSpacingShift : SpacingShift id :=
  fun _ => ⟨1, one_ne_zero, fun _ => by simp⟩

theorem powerSpacingShift (d ξ : ℝ) : SpacingShift (fun s => d * Real.exp (-ξ*s)) := by
  intro z
  refine ⟨Real.exp (ξ*z), (Real.exp_pos _).ne', ?_⟩
  intro u
  dsimp only
  rw [show -ξ*(u-z) = -ξ*u + ξ*z by ring, Real.exp_add]
  simp only [neg_mul_neg, mul_zero, Real.exp_zero, mul_one]
  ring

private theorem designJoint [TopologicalSpace X] (hrow : Continuous row)
    {g : I → Fin d → ℝ} {c : Fin d → ℝ} (hg : Tendsto g L (𝓝 c)) (x : X) :
    Tendsto (fun ix : I × X => designMap row (g ix.1) ix.2) (L ×ˢ 𝓝 x)
      (𝓝 (designMap row c x)) := by
  change Tendsto (fun ix : I × X => ∑ j, row ix.2 j * g ix.1 j) _ (𝓝 (∑ j, row x j * c j))
  exact tendsto_finset_sum Finset.univ (fun j _ =>
    (((continuous_apply j).comp hrow).continuousAt.tendsto.comp tendsto_snd).mul
      ((tendsto_pi_nhds.mp hg j).comp tendsto_fst))

/-- Lemma 9.1(vi). Comparing the fitted spacings at two multipliers cancels
the covariate factor. Compactness upgrades convergence near each covariate
to uniform convergence over the entire support. -/
theorem conditionalSpacingRatios [L.NeBot] [TopologicalSpace X] [CompactSpace X]
    (D : Domain e F) (shift : SpacingShift D.shape) (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (hrow : Continuous row)
    (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (one : Fin d → ℝ) (intercept : ∀ x, designMap row one x = 1)
    (hp : Tendsto p L (𝓝[>] (0 : ℝ))) (hM : Tendsto M L (𝓝 m)) (hm : 0 < m) (hm1 : m ≠ 1)
    {N : I → ℝ} {l : ℝ} (hN : Tendsto N L (𝓝 l)) (hl : 0 < l)
    (hQ : ∀ᶠ u in 𝓝[>] (0 : ℝ), QuantileCut F u (Q u)) :
    TendstoUniformly (fun i x => designMap row (b (N i*p i)-b (p i)) x /
      designMap row (b (M i*p i)-b (p i)) x)
      (fun _ => (D.shape (Real.log l)-D.shape 0)/(D.shape (Real.log m)-D.shape 0)) L := by
  have hcut : ∀ᶠ i in L, QuantileCut F (p i) (Q (p i)) := hp.eventually hQ
  let a := fun i => D.scale (Q (p i))
  let z := fun i => D.center (Q (p i))
  have lin {mult : I → ℝ} {v : ℝ} (hv : 0 < v) (hV : Tendsto mult L (𝓝 v)) (x : X) :
      Tendsto (fun ix : I × X => (designMap row (b (mult ix.1*p ix.1)) ix.2 - z ix.1)/a ix.1)
        (L ×ˢ 𝓝 x) (𝓝 (D.shape (Real.log v-Real.log (K x)))) := by
    obtain ⟨c,hc,hcoef,_⟩ := regressionCoefficients D model rank B bound one intercept hp hV hv hQ
    simpa [a,z,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,intercept,
      div_eq_inv_mul,hc] using designJoint hrow hcoef x
  apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  obtain ⟨c,hc,hshift⟩ := shift (Real.log (K x))
  have hb : Tendsto (fun ix : I × X => (designMap row (b (p ix.1)) ix.2 - z ix.1)/a ix.1)
      (L ×ˢ 𝓝 x) (𝓝 (D.shape (-Real.log (K x)))) := by
    simpa using lin zero_lt_one (tendsto_const_nhds (x := (1:ℝ))) x
  have hd := sub_ne_zero.mpr (D.mono.injective.ne (Real.log_ne_zero_of_pos_of_ne_one hm hm1))
  have hden : D.shape (Real.log m - Real.log (K x)) - D.shape (-Real.log (K x)) ≠ 0 := by
    rw [hshift]
    exact mul_ne_zero hc hd
  have h := ((lin hl hN x).sub hb).div ((lin hm hM x).sub hb) hden
  rw [hshift, hshift, mul_div_mul_left _ _ hc] at h
  have ha : ∀ᶠ ix : I × X in L ×ˢ 𝓝 x, a ix.1 ≠ 0 :=
    tendsto_fst.eventually ((D.atQuantile model.reference hp hcut).scale_pos.mono (fun _ h => h.ne'))
  have h' : Tendsto (fun ix : I × X => designMap row (b (N ix.1*p ix.1)-b (p ix.1)) ix.2 /
      designMap row (b (M ix.1*p ix.1)-b (p ix.1)) ix.2) (L ×ˢ 𝓝 x)
      (𝓝 ((D.shape (Real.log l)-D.shape 0)/(D.shape (Real.log m)-D.shape 0))) := by
    apply h.congr'
    filter_upwards [ha] with ix hai
    simp only [Pi.div_apply, Pi.sub_apply, map_sub, ← sub_div,
      sub_sub_sub_cancel_right, div_div_div_cancel_right₀ hai]
  exact (tendsto_const_nhds.prodMk_nhds h').mono_right (nhds_le_uniformity _)

/-- Substituting the power test map recovers the ratio of power spacings
in (9.8) and (9.2)(iii). -/
theorem powerShapeRatio (d ξ l m : ℝ) (hd : d ≠ 0) (hl : 0 < l) (hm : 0 < m) :
    (d*Real.exp (-ξ*Real.log l) - d*Real.exp (-ξ*0)) /
      (d*Real.exp (-ξ*Real.log m) - d*Real.exp (-ξ*0)) =
      (l^(-ξ)-1)/(m^(-ξ)-1) := by
  rw [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hm]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [mul_comm (Real.log l), mul_comm (Real.log m)]
  simpa only [mul_sub, mul_one] using mul_div_mul_left (Real.exp (-ξ*Real.log l)-1)
    (Real.exp (-ξ*Real.log m)-1) hd

end ExtremalQR.RegressionTails
