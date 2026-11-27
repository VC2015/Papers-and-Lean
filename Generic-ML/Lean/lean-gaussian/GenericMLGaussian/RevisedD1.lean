import GenericMLGaussian.RevisedD1Design
import GenericMLGaussian.PaperJConditional

/-! Lemma D.1 under the third-moment assumptions of the revised manuscript.
The joint design distribution includes the training records and the split.
The conditional evaluation kernel applies the learned map to fresh iid rows. -/
open Filter Finset Set MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise
namespace GenericML.RevisedD1
open GaussianOLS GaussianOLSMoments MatrixStudentization
noncomputable section
local instance {d : ℕ} : Convexity.ConvexSpace ℝ (Eucl d) := Convexity.ConvexSpace.ofModule

variable {d : ℕ} {c C : ℝ} {ι U : Type*} {l : Filter ι} {H : ι → Type*}
  [MeasurableSpace U] [∀ i, MeasurableSpace (H i)]
  (n : ι → ℕ) (grow : Tendsto n l atTop)
  (P : ι → Measure U) [∀ i, IsProbabilityMeasure (P i)]
  (μ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (μ i)]
  (f : ∀ i, H i × U → Obs d) (mf : ∀ i, Measurable (f i))
  (reg : ∀ i, Set (H i)) (mreg : ∀ i, MeasurableSet (reg i))
  (regular : ∀ p > 0, ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ p)

include grow mf mreg regular

/-- For either standardizer the conditional convex-set error converges in
outer probability. The marginal convex-set error tends to zero as well. -/
theorem paperD1Gaussian (hc : 0<c) (hC : 0≤C) (feasible : Bool)
    (T : ∀ i, H i × rowSample d (n i) → Eucl d) (mT : ∀ i, Measurable (T i))
    (data : ∀ i h, h ∈ reg i → ∃ r : RegularLaw d c C,
      (P i).map (fun z => f i (h,z)) = r.law ∧ ∀ w, T i (h,w) = statistic r feasible w)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    let κ := fun i => learnedRowsKernel (P i) (n i) (f i)
    ∀ᶠ i in l,
      (μ i).real {h | ∃ A : Set (Eucl d), MeasurableSet A ∧ Convexity.IsConvexSet ℝ A ∧
        e < |(κ i h).real ((fun w => T i (h,w)) ⁻¹' A) - (stdGaussian _).real A|} ≤ p ∧
      ∀ A : Set (Eucl d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
        |((μ i ⊗ₘ κ i).map (T i)).real A - (stdGaussian _).real A| ≤ e := by
  let s := learnedDesign n grow P μ f mf reg mreg regular
  have rep := represents n grow P μ f mf reg mreg regular hC feasible T
    (fun r => r.statistic feasible) (fun r _ => statistic r feasible)
    (fun r {_} hm w => iidStatistic r hC hm feasible w) data
  exact BlockPaper.paperJGaussianAllDimensions s hc (hC.trans (le_max_left _ _)) feasible
    (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ t ht q hq => .of_forall (fun _ => zeroBound μ t q ht hq)) T mT rep e p he hp

/-- Conditional and marginal consistency of the empirical sandwich multiplied
by the inverse population sandwich, in the maximum-entry norm. -/
theorem paperD1Covariance (hc : 0<c) (hC : 0≤C)
    (T : ∀ i, H i × rowSample d (n i) → ℝ) (mT : ∀ i, Measurable (T i))
    (data : ∀ i h, h ∈ reg i → ∃ r : RegularLaw d c C,
      (P i).map (fun z => f i (h,z)) = r.law ∧ ∀ w, T i (h,w) = covarianceError r w)
    (threshold e p : ℝ) (hthr : 0<threshold) (he : 0<e) (hp : 0<p) :
    let κ := fun i => learnedRowsKernel (P i) (n i) (f i)
    ∀ᶠ i in l,
      (μ i).real {h | e < (κ i h).real {w | threshold ≤ T i (h,w)}} ≤ p ∧
      ((μ i ⊗ₘ κ i).map (T i)).real (Ici threshold) ≤ e := by
  let s := learnedDesign n grow P μ f mf reg mreg regular
  have rep := represents n grow P μ f mf reg mreg regular hC true T
    (fun r => r.covError true) (fun r _ => covarianceError r)
    (fun r {_} hm w => iidCovError r hC hm w) data
  exact BlockPaper.paperJCovariance s hc (hC.trans (le_max_left _ _)) true
    (fun _ _ => 0) (fun _ => measurable_const)
    (fun t ht q hq => .of_forall (fun _ => zeroBound μ t q ht hq)) T mT rep threshold e p hthr he hp

end
end GenericML.RevisedD1
