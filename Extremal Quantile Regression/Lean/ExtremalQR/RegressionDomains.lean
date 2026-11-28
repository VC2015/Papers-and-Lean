import ExtremalQR.FrechetRegressionTests
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

inductive RegressionDomain (F : ℝ → ℝ) : (e : Endpoint) → Domain e F → Bool → Prop
  | full {e} (A : Domain e F) (shape : A.shape = id ∨ ∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) :
      RegressionDomain F e A false
  | frechet (ξ : ℝ) (hξ : 0 < ξ) (domain : ∀ c : ℝ, 0 < c →
      Tendsto (fun z => F (c*z)/F z) atBot (𝓝 (c ^ (-1/ξ)))) :
      RegressionDomain F .negInf (Domain.power ξ (-1) (Or.inr ⟨rfl,hξ⟩)
        (by simpa [Endpoint.filter] using eventually_lt_atBot (0:ℝ)) domain) true

theorem RegressionDomain.shapes {F e A restricted} (h : RegressionDomain F e A restricted) :
    A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      ∃ ξ > (0:ℝ), A.shape = fun s => -Real.exp (-ξ*s) := by
  cases h with
  | full A shape => exact shape.imp_right Or.inl
  | frechet ξ hξ domain => exact Or.inr (Or.inr ⟨ξ,hξ,by funext s; simp [Domain.power]⟩)

theorem all_domain_regression_tests {Ω Ω' D : Type*} {d : ℕ} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    ∀ (δ : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) →
    0 < δ → (∀ j, (∀ d, v j d < 0) ∨ ∃ d, 0 < v j d) →
    ∀ (τ : Fin d → ℕ → ℝ) (k : Fin d → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    let J := fun w i => A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2))
    let X := fun n w j => sampleValue n (fun i => (norm n (Z i w)).1) (fun i => (Z i w).2) (v j) (τ j n) δ
    let Q := fun w j => poissonValue (J w) (fun i => (Y i w).2) (v j) (∫ z, v j z.2 ∂ν) (k j) δ
    ∀ U : Set (Fin d → EReal), IsOpen U →
      R (Q ⁻¹' U) ≤ liminf (fun n => P {w | (fun j => (X n w j : EReal)) ∈ U}) atTop := by
  cases chart with
  | frechet ξ hξ domain =>
    exact frechet_paper_tests P ν Z marg μ G mG conditional r q hq ξ hξ domain K cK r1 pK R Y mY indY law
  | full A shape =>
    intro norm sample δ v cv _ _ τ k rank J X Q U op
    obtain ⟨H,b⟩ := (isCompact_range cK.abs).bddAbove
    apply paper_finite_open P ν Z marg μ G mG conditional A r q hq K H (fun x => b (mem_range_self x)) r1 cK.measurable pK
      R Y mY indY law sample δ v cv Finset.univ (shape.imp_right Or.inl) τ k rank _ _ U op
    · simp
    · simp
end
end ExtremalQR.Extreme
