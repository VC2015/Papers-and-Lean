import ExtremalQR.RegressionDomains
import ExtremalQR.InteriorArrivalBound
import ExtremalQR.CanonicalRegressionArgmin
import ExtremalQR.RegressionDesignMean
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

/-- Weak convergence of random vectors on possibly different probability spaces. -/
def WeakLimit {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] (P : ProbabilityMeasure Ω) (R : ProbabilityMeasure Ω')
    (x : ℕ → Ω → E) (c : Ω' → E) : Prop :=
  ∃ (mx : ∀ n, AEMeasurable (x n) P) (mc : AEMeasurable c R),
    Tendsto (fun n => P.map (mx n)) atTop (𝓝 (R.map mc))

/-- The uncentered joint estimator law (4.9). The observed response equals
the residual plus the reference regression line. The limiting uniqueness
hypothesis is imposed on exactly the design domain of the tail type. -/
theorem regression_quantile_limit {Ω Ω' D E : Type*} {l : ℕ} [Nonempty (Fin l)] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    ∀ (τ : Fin l → ℕ → ℝ) (k : Fin l → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    ∀ (β : ℕ → Ω → Fin l → E) (c : Ω' → Fin l → E), (∀ n, Measurable (β n)) → Measurable c →
    let response := fun w t => (Z t w).1 + X (Z t w).2 βr
    let obj := fun n w i z => ∑ t ∈ Finset.range n, checkLoss (τ i n) (response w t-X (Z t w).2 z)
    let J := fun w t => A.shape (Real.log (markedArrivalTime (fun j => Y j w) (t+1)/K (Y t w).2))
    let V := fun w i => Tightness.criterion (fun z => ∫ p, X p.2 z ∂ν) (fun t => X (Y t w).2) (J w) (k i)
    let C := {z : E | restricted = true → ∀ d, X d z ≤ 0}
    (∀ᶠ n in atTop, ∀ᵐ w ∂P, ∀ i z, obj n w i (β n w i) ≤ obj n w i z) →
    (∀ᵐ w ∂ R, ∀ i, c w i ∈ C ∧ ∀ z ∈ C, z ≠ c w i → V w i (c w i) < V w i z) →
    WeakLimit ⟨P,inferInstance⟩ ⟨R,inferInstance⟩
      (fun n w i => (A.scale (q n))⁻¹ • (β n w i-βr-A.center (q n) • one)) c := by
  classical
  intro norm sample X cX one βr intercept τ k level β c mβ mc response obj J V C opt unique
  let hat := fun n w i => (A.scale (q n))⁻¹ • (β n w i-βr-A.center (q n) • one)
  have mh (n) : Measurable (hat n) := measurable_pi_lambda _ fun i =>
    (((measurable_pi_apply i).comp (mβ n)).sub_const βr |>.sub_const _).const_smul _
  refine ⟨fun n => (mh n).aemeasurable,mc.aemeasurable,?_⟩
  obtain ⟨m,mean⟩ := regression_design_mean ν X cX
  have vEq w i : Tightness.criterion m (fun t => X (Y t w).2) (J w) (k i) = V w i := by
    change Tightness.criterion (⇑m) _ _ _ = _
    rw [show (⇑m) = (fun z => ∫ p, X p.2 z ∂ν) from funext mean]
  obtain ⟨H,bound⟩ := (isCompact_range cK.abs).bddAbove
  have cv z : Continuous (fun d => X d z) := cX.clm_apply continuous_const
  have active := interior_arrival_bound R μ Y mY indY law A K H (fun x => bound (mem_range_self x)) pK chart.shapes
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  have negative : restricted = true → ∀ w t, J w t ≤ 0 := by
    intro res
    have form : ∃ ξ > (0:ℝ), A.shape = fun s => -Real.exp (-ξ*s) := by
      cases chart with
      | full _ _ => contradiction
      | frechet ξ hξ dom => exact ⟨ξ,hξ,by funext s; simp [Domain.power]⟩
    obtain ⟨ξ,hξ,h⟩ := form
    intro w t
    dsimp only [J]; rw [h]; exact neg_nonpos.mpr (Real.exp_pos _).le
  apply canonical_regression_argmin (⟨P,inferInstance⟩ : ProbabilityMeasure Ω)
    (⟨R,inferInstance⟩ : ProbabilityMeasure Ω') X ((cX.comp continuous_snd).clm_apply continuous_fst) one intercept m
    (fun n w t => (norm n (Z t w)).1) (fun w t => (Z t w).2) J (fun w t => (Y t w).2) τ k 1 hat c
    (fun n => (mh n).aemeasurable) mc.aemeasurable
  · filter_upwards [opt,(A.atQuantile r hp hq).scale_pos] with n hn hs
    filter_upwards [hn] with w hw
    intro i z
    have h := normalized_regression_minimizes (fun d => (X d).toLinearMap) one intercept n
      (response w) (fun t => (Z t w).2) (β n w i) βr (τ i n) 1 (A.center (q n)) (A.scale (q n)) hs (hw i) z
    simpa only [response,ContinuousLinearMap.coe_coe,add_sub_cancel_right] using h
  · filter_upwards [unique,active,frechet_arrival_exterior R μ Y mY indY law] with w hw ha ext
    intro i z hz
    rw [vEq]
    by_cases h : z ∈ C
    · exact (hw i).2 z h hz
    have outside : restricted = true ∧ ∃ d, 0 < X d z := by simpa [C,not_forall,not_le] using h
    have inf : V w i z = ⊤ := ext _ (cv z) outside.2 _ (negative outside.1 w) _
    obtain ⟨B,hB⟩ := Tightness.finite_anchor m (fun t => X (Y t w).2) (J w) (k i) (-one)
      (ha _ (cv _) (fun d => by simp [intercept]))
    rw [vEq] at hB
    have cmp : V w i (c w i) ≤ V w i (-one) := by
      by_cases eq : -one = c w i
      · rw [eq]
      · exact ((hw i).2 _ (fun _ d => by simp [intercept]) eq).le
    rw [inf]
    exact (cmp.trans hB).trans_lt (EReal.coe_lt_top _)
  · exact active.mono fun w hw z hz => hw _ (cv z) hz
  · intro t v idx reg U op
    have laws := all_domain_regression_tests P ν Z marg μ G mG conditional A chart r q hq K cK r1 pK
      R Y mY indY law sample 1 (fun j d => X d (v j)) (fun j => cv _) zero_lt_one reg
      (fun j => τ (idx j)) (fun j => k (idx j)) (fun j => level _) U op
    simpa only [poissonValue,Tightness.criterion,Tightness.partialCriterion,mean] using laws
end
end ExtremalQR.Extreme
