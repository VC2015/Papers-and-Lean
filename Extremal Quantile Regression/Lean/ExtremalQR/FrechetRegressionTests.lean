import ExtremalQR.PaperCriterionTests
import ExtremalQR.FrechetExterior
import ExtremalQR.ExteriorArrivalCriterion
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical ENNReal
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

theorem frechet_paper_tests {Ω Ω' D : Type*} {d : ℕ} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {F : ℝ → ℝ} (r : Reference .negInf F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (ξ : ℝ) (hξ : 0 < ξ) (domain : ∀ c : ℝ, 0 < c →
      Tendsto (fun z => F (c*z)/F z) atBot (𝓝 (c ^ (-1/ξ))))
    (K : D → ℝ) (cK : Continuous K)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K atBot)
    (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let A := Domain.power (e := Endpoint.negInf) ξ (-1) (Or.inr ⟨rfl,hξ⟩)
      (by simpa [Endpoint.filter] using eventually_lt_atBot (0:ℝ)) domain
    let norm : ℕ → ℝ × D → ℝ × D := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P ∨ StationarySampling P ν Z A.shape norm) →
    ∀ (δ : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) →
    0 < δ → (∀ j, (∀ d, v j d < 0) ∨ ∃ d, 0 < v j d) →
    ∀ (τ : Fin d → ℕ → ℝ) (k : Fin d → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    let J := fun w i => A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2))
    let X := fun n w j => sampleValue n (fun i => (norm n (Z i w)).1) (fun i => (Z i w).2) (v j) (τ j n) δ
    let Q := fun w j => poissonValue (J w) (fun i => (Y i w).2) (v j) (∫ z, v j z.2 ∂ν) (k j) δ
    ∀ U : Set (Fin d → EReal), IsOpen U →
      R (Q ⁻¹' U) ≤ liminf (fun n => P {w | (fun j => (X n w j : EReal)) ∈ U}) atTop := by
  classical
  intro A norm sample δ v cv hd regular τ k rank J X Q U op
  let I := Finset.univ.filter fun j => ∀ x, v j x < 0
  have outside j (hj : j ∉ I) : ∃ x, 0 < v j x := (regular j).resolve_left (by simpa [I] using hj)
  obtain ⟨H,bound⟩ := (isCompact_range cK.abs).bddAbove
  have bounded x : |K x| ≤ H := bound (mem_range_self x)
  apply paper_finite_open P ν Z marg μ G mG conditional A r q hq K H bounded r1 cK.measurable pK
    R Y mY indY law sample δ v cv I (Or.inr (Or.inr ⟨ξ,hξ,by funext s; simp [A,Domain.power],hd,
      fun i hi => (Finset.mem_filter.mp hi).2⟩)) τ k rank _ _ U op
  · obtain ⟨α,decay,mix⟩ := sample.elim (iid_observation_mixing P Z (fun i => (marg i).measurable))
      (fun h => h.2.1)
    intro i hi b
    have lim := frechet_stationary_exterior P ν μ Z marg α decay mix G mG conditional r q hq ξ hξ domain
      K cK pK r1 (v i) (cv i) (outside i hi) δ hd (τ i) (k i) (rank i) b
    have eq (w n j) : (norm n (Z j w)).1 = (-1/q n)*(Z j w).1 := by
      dsimp [norm,A,Domain.power]
      ring
    have hx n w : X n w i = -τ i n*(∑ j ∈ Finset.range n, v i (Z j w).2) +
        ∑ j ∈ Finset.range n, cutHinge δ ((-1/q n)*(Z j w).1) (v i (Z j w).2) := by
      simp only [X,sampleValue,eq]; ring
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim
    change Tendsto (fun n => P {w | X n w i ≤ b}) atTop (𝓝 0)
    simpa only [hx,Function.comp_def,Measure.real,ENNReal.ofReal_toReal (measure_ne_top P _),ENNReal.ofReal_zero] using h
  · filter_upwards [frechet_arrival_exterior R μ Y mY indY law] with w hw
    intro i hi
    have top := hw (v i) (cv i) (outside i hi) (J w)
      (fun j => by simp [J,A,Domain.power, (Real.exp_pos _).le]) (-k i * ∫ z, v i z.2 ∂ν)
    change (⨆ s : Finset ℕ, ((-k i * (∫ z, v i z.2 ∂ν) +
      ∑ j ∈ s, hinge (J w j) (v i (Y j w).2) : ℝ) : EReal)) - _ = ⊤
    rw [top]
    simp
end
end ExtremalQR.Extreme
