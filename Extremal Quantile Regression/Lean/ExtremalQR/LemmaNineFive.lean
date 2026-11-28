import ExtremalQR.PhysicalRegressionWeak
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology CompactlySupported NNReal ENNReal
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

def markedPathLaw {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ] :
    ProbabilityMeasure (ℕ → ℝ × D) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  exact ⟨Measure.infinitePi (fun _ : ℕ => (expMeasure 1).prod μ),inferInstance⟩

theorem markedPathLaw_coordinates {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ] :
    (∀ i : ℕ, MeasurePreserving (fun z : ℕ → ℝ × D => z i) (markedPathLaw μ).toMeasure ((expMeasure 1).prod μ)) ∧
      iIndepFun (fun (i : ℕ) (z : ℕ → ℝ × D) => z i) (markedPathLaw μ).toMeasure := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  exact iid_coordinates ((expMeasure 1).prod μ)

theorem paper_axes {shape : ℝ → ℝ}
    (forms : shape = id ∨ (∃ ξ < (0:ℝ), shape = fun s => Real.exp (-ξ*s)) ∨
      ∃ ξ > (0:ℝ), shape = fun s => -Real.exp (-ξ*s)) : Nonempty (PaperPointAxis shape) := by
  rcases forms with rfl|⟨ξ,h,rfl⟩|⟨ξ,h,rfl⟩
  · exact ⟨gumbelPointAxis⟩
  · exact ⟨weibullPointAxis ξ h⟩
  · exact ⟨frechetPointAxis ξ h⟩

/-- Lemma 9.5 (i)–(ii). The empirical point measures converge weakly
on the original response and design space. The limit is constructed on
the infinite product of unit exponential spacings and independent marks.
Its Laplace functional specifies the Poisson law with intensity K(x) dh(u)
dF_X(x), and its Dirac atoms have the representation in the paper. -/
theorem lemma_9_5 {Ω D : Type*} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace D] [BorelSpace D]
    (P : ProbabilityMeasure Ω) (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P.toMeasure ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (C : PaperPointAxis A.shape) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (cK : Continuous K)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (pK : ∀ x, 0 < K x) :
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P.toMeasure ∨ StationarySampling P.toMeasure ν Z A.shape norm) →
    let p := markedPathLaw μ
    let space := Ico C.lo C.hi × D
    ∃ M : (ℕ → ℝ × D) → VaguePointMeasure space,
      Extreme.WeakLimit P p (fun n w => transportPoints (C.physicalMap A.mono) (C.row n (fun i => norm n (Z i w)))) M ∧
      (∀ f : space →C_c ℝ, (∀ z, 0 ≤ f z) →
        (∫ w, Real.exp (-(M w).eval f) ∂ p) = Real.exp (∫ x, K x *
          (∫ s in Ioi (0:ℝ), Real.exp (-f (C.homeomorph A.mono s.toNNReal,x))-1) ∂ μ)) ∧
      (∀ᵐ z ∂ p.toMeasure, let atom := fun i => C.physicalMap A.mono (arrivalLocation K z i)
        (M z).measure = Measure.sum (fun i => Measure.dirac (atom i)) ∧
          ∀ i, (atom i).1.val = (A.shape (Real.log (markedArrivalTime z (i+1)/K (z i).2)):EReal) ∧ (atom i).2 = (z i).2) := by
  intro norm sample p space
  obtain ⟨H,b⟩ := (isCompact_range cK.abs).bddAbove
  have bounded (x) := b (mem_range_self x)
  let bound := fun x => (le_abs_self _).trans (bounded x)
  obtain ⟨margY,ind⟩ := markedPathLaw_coordinates μ
  let Y := fun (i : ℕ) (w : ℕ → ℝ × D) => w i
  have mY (i) : Measurable (Y i) := measurable_pi_apply i
  have law (i) : p.toMeasure.map (Y i) = (expMeasure 1).prod μ := (margY i).map_eq
  refine ⟨physicalArrivals C A.mono K pK H bound,?_,?_,?_⟩
  · exact physical_regression_weak P ν Z marg μ G mG conditional A C r q hq K H bounded r1
      cK.measurable pK p Y mY ind law sample
  · exact physical_arrival_laplace C A.mono p.toMeasure μ Y mY ind law K cK.measurable pK H bound
  · exact physical_arrival_representation C A.mono p.toMeasure μ Y mY ind law K pK H bound
end
end ExtremalQR.PointProcess
