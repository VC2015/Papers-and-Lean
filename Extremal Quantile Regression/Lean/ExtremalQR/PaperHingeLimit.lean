import ExtremalQR.NormalizedHingeIntegrals
import ExtremalQR.PaperSampling

/-! Equation (9.35) under either sampling clause of the revised
Theorem 4.1. The stationary hypothesis tests only the open continuity
rectangles; the proof chooses the response window from the tail domain. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical BoundedContinuousFunction
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section
theorem paper_joint_hinge_integrals {Ω Ω' D : Type*} {d : ℕ} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P ∨ StationarySampling P ν Z A.shape norm) →
    ∀ (δ : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) →
    (A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      (∃ ξ > (0:ℝ), A.shape = (fun s => -Real.exp (-ξ*s)) ∧ 0 < δ ∧ ∀ i x, v i x < 0)) →
    let g := fun z : ℝ × D => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => cutHinge δ z.1 (v i z.2))
    ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i) g (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro norm sampling δ v cv domain
  obtain ⟨u,hd,upper⟩ := hinge_chart_upper v cv δ A.shape domain
  apply normalized_joint_hinge_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK
    R Y mY indY law δ u v cv hd upper
  intro m a _ dis S
  rcases sampling with ind | stationary
  · exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
      (fun _ _ _ _ ne => dis ne) (.inl ind)
  · exact stationary_regression_band_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK S a
      (fun _ _ _ _ ne => dis ne) stationary
end
end ExtremalQR.Extreme
