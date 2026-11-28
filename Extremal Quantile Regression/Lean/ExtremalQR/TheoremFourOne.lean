import ExtremalQR.RegressionQuantileLimit
import ExtremalQR.ExtremePopulationCenter
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical ENNReal
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

private theorem map_sub_eq_center {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (p : ProbabilityMeasure A)
    (f : A → E) (mf : AEMeasurable f p) (b : E) :
    p.map (mf.sub (aemeasurable_const (b := b))) = Centering.center (p.map mf) b := by
  apply Subtype.ext
  exact (AEMeasurable.map_map_of_aemeasurable (measurable_id.sub_const b).aemeasurable mf).symm

theorem WeakLimit.center {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : ProbabilityMeasure Ω} {R : ProbabilityMeasure Ω'} {x : ℕ → Ω → E} {c : Ω' → E}
    (law : WeakLimit P R x c) {shift : ℕ → E} {η : E} (lim : Tendsto shift atTop (𝓝 η)) :
    WeakLimit P R (fun n w => x n w-shift n) (fun w => c w-η) := by
  obtain ⟨mx,mc,h⟩ := law
  refine ⟨fun n => (mx n).sub aemeasurable_const,mc.sub aemeasurable_const,?_⟩
  have sample : (fun n => P.map ((mx n).sub (aemeasurable_const (b := shift n)))) =
      (fun n => Centering.center (P.map (mx n)) (shift n)) := funext fun n => map_sub_eq_center P (x n) (mx n) (shift n)
  rw [sample,map_sub_eq_center R c mc η]
  exact Centering.tendsto_center h lim

/-- Theorem 4.1, (4.9) and (4.10). The identity at all design points
characterizes each shift uniquely by R2. The three evaluations in (4.11)
are given by the Gumbel and signed-power identities below. -/
theorem theorem_4_1 {Ω Ω' D E : Type*} {l : ℕ} [Nonempty (Fin l)] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) {restricted : Bool} (chart : RegressionDomain F e A restricted) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (cK : Continuous K)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P ∨ StationarySampling P ν Z A.shape norm) →
    ∀ (X : D → E →L[ℝ] ℝ), Continuous X → ∀ (one βr : E), (∀ d, X d one = 1) →
    (∀ z : E, z ≠ 0 → 0 < ∫ y, (X y.2 z)^2 ∂ν) →
    ∀ (τ : Fin l → ℕ → ℝ) (k : Fin l → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    (∀ j, 0 < k j) →
    ∀ (βτ : ℝ → E), (∀ d, ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut (G d) p (X d (βτ p-βr))) →
    ∀ (β : ℕ → Ω → Fin l → E) (c : Ω' → Fin l → E), (∀ n, Measurable (β n)) → Measurable c →
    let response := fun w t => (Z t w).1 + X (Z t w).2 βr
    let obj := fun n w i z => ∑ t ∈ Finset.range n, checkLoss (τ i n) (response w t-X (Z t w).2 z)
    let J := fun w t => A.shape (Real.log (markedArrivalTime (fun j => Y j w) (t+1)/K (Y t w).2))
    let V := fun w i => Tightness.criterion (fun z => ∫ p, X p.2 z ∂ν) (fun t => X (Y t w).2) (J w) (k i)
    let C := {z : E | restricted = true → ∀ d, X d z ≤ 0}
    (∀ᶠ n in atTop, ∀ᵐ w ∂P, ∀ i z, obj n w i (β n w i) ≤ obj n w i z) →
    (∀ᵐ w ∂ R, ∀ i, c w i ∈ C ∧ ∀ z ∈ C, z ≠ c w i → V w i (c w i) < V w i z) →
    WeakLimit ⟨P,inferInstance⟩ ⟨R,inferInstance⟩
      (fun n w i => (A.scale (q n))⁻¹ • (β n w i-βr-A.center (q n) • one)) c ∧
    ∃ η : Fin l → E, (∀ j d, X d (η j) = A.shape (Real.log (k j)-Real.log (K d))) ∧
      WeakLimit ⟨P,inferInstance⟩ ⟨R,inferInstance⟩
        (fun n w i => (A.scale (q n))⁻¹ • (β n w i-βτ (τ i n))) (fun w i => c w i-η i) := by
  intro norm sample X cX one βr intercept posdef τ k levels hk βτ cuts β c mβ mc response obj J V C opt unique
  let law := regression_quantile_limit P ν Z marg μ G mG conditional A chart r q hq K cK r1 pK
    R Y mY indY law sample X cX one βr intercept τ k levels β c mβ mc opt unique
  refine ⟨law,?_⟩
  let L : E →ₗ[ℝ] (D → ℝ) := LinearMap.pi fun d => (X d).toLinearMap
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra ne
    have zero (d) : X d z = 0 := congrFun hz d
    simpa [zero] using posdef z ne
  choose η fit converge using fun j => population_center_exists L inj one intercept A r q hq G K pK
    r1.tendsto_at (τ j) (k j) (hk j) (levels j) (fun n => βτ (τ j n)) βr (fun d => (extreme_levels_small _ (hk j) (levels j)).eventually (cuts d))
  refine ⟨η,fit,?_⟩
  have lim : Tendsto (fun n j => (A.scale (q n))⁻¹ • (βτ (τ j n)-βr-A.center (q n) • one)) atTop (𝓝 η) :=
    tendsto_pi_nhds.mpr converge
  have h := law.center lim
  have eq (n w) : (fun i => (A.scale (q n))⁻¹ • (β n w i-βr-A.center (q n) • one)) -
      (fun j => (A.scale (q n))⁻¹ • (βτ (τ j n)-βr-A.center (q n) • one)) =
      (fun i => (A.scale (q n))⁻¹ • (β n w i-βτ (τ i n))) :=
    funext fun i => normalized_population_sub _ _ _ _ _ _
  simpa only [eq] using h

/-- With the index vector of Theorem 3.1 the identified Gumbel shift is
exactly the first line of (4.11). -/
theorem eta_gumbel_eq {D E : Type*} [AddCommGroup E] [Module ℝ E] (X : E →ₗ[ℝ] (D → ℝ))
    (rank : Function.Injective X) (one c η : E) (intercept : ∀ d, X one d = 1) (K : D → ℝ)
    (form : ∀ d, K d = Real.exp (-(X c d))) (k : ℝ)
    (fit : ∀ d, X η d = Real.log k - Real.log (K d)) : η = c+Real.log k • one :=
  rank (funext fun d => (fit d).trans (population_eta_gumbel X one c intercept K form k d).symm)

/-- The sign is minus for type 2 and plus for type 3 in (4.11). -/
theorem eta_power_eq {D E : Type*} [AddCommGroup E] [Module ℝ E] (X : E →ₗ[ℝ] (D → ℝ))
    (rank : Function.Injective X) (c η : E) (ξ d k : ℝ) (hξ : ξ ≠ 0) (hk : 0 < k)
    (K : D → ℝ) (pos : ∀ x, 0 < X c x) (form : ∀ x, K x = (X c x) ^ (1/ξ))
    (fit : ∀ x, X η x = d*Real.exp (-ξ*(Real.log k-Real.log (K x)))) :
    η = (d*k^(-ξ)) • c :=
  rank (funext fun x => (fit x).trans (population_eta_power X c ξ d k hξ hk K pos form x).symm)
end
end ExtremalQR.Extreme
