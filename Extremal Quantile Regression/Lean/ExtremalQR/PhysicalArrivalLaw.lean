import ExtremalQR.PhysicalPointRows
import ExtremalQR.ArrivalLaplace
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal NNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {shape : ℝ → ℝ} {D Ω : Type*} [MeasurableSpace Ω] [MetricSpace D] [CompactSpace D]
  [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]

def physicalArrivals (C : PaperPointAxis shape) (mono : StrictMono shape) (K : D → ℝ) (pK : ∀ x, 0 < K x)
    (H : ℝ) (bound : ∀ x, K x ≤ H) (z : ℕ → ℝ × D) : VaguePointMeasure (Ico C.lo C.hi × D) :=
  transportPoints (C.physicalMap mono) (arrivalPointMeasure K pK H bound z)

/-- Poisson Laplace functional on the original response domain, tested
against every nonnegative continuous compactly supported function. Integration
in s against Lebesgue measure is integration in u against dh(u). -/
theorem physical_arrival_laplace (C : PaperPointAxis shape) (mono : StrictMono shape)
    (R : Measure Ω) [IsProbabilityMeasure R] (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y R)
    (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (mK : Measurable K) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (f : (Ico C.lo C.hi × D) →C_c ℝ) (pos : ∀ z, 0 ≤ f z) :
    (∫ w, Real.exp (-(physicalArrivals C mono K pK H bound (fun j => Y j w)).eval f) ∂ R) =
      Real.exp (∫ x, K x * (∫ s in Ioi (0:ℝ), Real.exp (-f (C.homeomorph mono s.toNNReal,x))-1) ∂ μ) := by
  simp only [physicalArrivals,transportPoints_eval]
  exact marked_point_laplace R μ Y mY ind law K mK pK H bound (pullPointTest (C.physicalMap mono) f) (fun z => pos _)

/-- The limiting random measure is pathwise the labelled Dirac sum in
(9.5)(ii); the response of the ith atom is h⁻¹(Γ_i/K(X_i)). -/
theorem physical_arrival_representation (C : PaperPointAxis shape) (mono : StrictMono shape)
    (R : Measure Ω) [IsProbabilityMeasure R] (μ : Measure D) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y R)
    (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H) :
    ∀ᵐ w ∂ R, let z := fun j => Y j w
      let atom := fun i => C.physicalMap mono (arrivalLocation K z i)
      (physicalArrivals C mono K pK H bound z).measure = Measure.sum (fun i => Measure.dirac (atom i)) ∧
      ∀ i, (atom i).1.val = (shape (Real.log (markedArrivalTime z (i+1) / K (z i).2)) : EReal) ∧ (atom i).2 = (z i).2 := by
  filter_upwards [arrivalPointMeasure_representation R μ Y mY ind law K pK H bound,marked_arrival_paths R μ Y mY ind law] with w rep path
  dsimp only
  constructor
  · change Measure.map (C.physicalMap mono) _ = _
    rw [rep.1,Measure.map_sum (C.physicalMap mono).continuous.measurable.aemeasurable]
    simp only [Measure.map_dirac (C.physicalMap mono).continuous.measurable]
  · intro i
    have pos : 0 < markedArrivalTime (fun j => Y j w) (i+1) := by
      rw [markedArrivalTime,Finset.sum_range_succ]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (path.1 j).le) (path.1 i)
    exact ⟨C.homeomorph_positive mono _ (div_pos pos (pK _)),rfl⟩
end
end ExtremalQR.PointProcess
