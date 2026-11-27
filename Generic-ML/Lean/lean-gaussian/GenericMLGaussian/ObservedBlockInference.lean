import GenericMLGaussian.ObservedBlockDesign
import GenericMLGaussian.PaperJConditional

/-! Lemma J.1 specialized to the observed weighted responses and covariates.
The fitted coefficient, block sandwich, population targets and both choices
of standardizer in the conclusion are functions of those observed rows. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace GenericML.ObservedBlocks.Study
noncomputable section
universe u v w
variable {ι : Type u} {l : Filter ι} {s : BlockPaper.Design.{u,v,w} ι l}
variable {d : ℕ} {c C : ℝ} (S : Study s d c C)
local instance : Convexity.ConvexSpace ℝ (BlockScore.E d) := Convexity.ConvexSpace.ofModule

theorem paperJObservedGaussian (hc : 0<c) (hC : 0≤C) (feasible : Bool)
    (mT : ∀ i, Measurable (S.statistic feasible i))
    (mD : feasible = true → ∀ i, Measurable (S.drift i))
    (drift : feasible = true → ∀ t > 0, ∀ p > 0, ∀ᶠ i in l,
      (s.μ i).real {h | t ≤ S.drift i h} ≤ p)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | ∃ A : Set (BlockScore.E d), MeasurableSet A ∧ Convexity.IsConvexSet ℝ A ∧
        e < |(s.κ i h).real ((fun z => S.statistic feasible i (h,z)) ⁻¹' A) - (stdGaussian _).real A|} ≤ p ∧
      ∀ A : Set (BlockScore.E d), MeasurableSet A → Convexity.IsConvexSet ℝ A →
        |((s.μ i ⊗ₘ s.κ i).map (S.statistic feasible i)).real A - (stdGaussian _).real A| ≤ e := by
  cases feasible
  · have rep := S.representsStatistic false
    apply BlockPaper.paperJGaussianAllDimensions s hc hC false (fun _ _ => 0)
      (fun _ => measurable_const) (by simp) _ mT _ e p he hp
    intro i h good
    obtain ⟨r,rg,_,law⟩ := rep i h good
    exact ⟨r,rg,by simp,law⟩
  · exact BlockPaper.paperJGaussianAllDimensions s hc hC true S.drift (mD rfl)
      drift _ mT (S.representsStatistic true) e p he hp

theorem paperJObservedCovariance (hc : 0<c) (hC : 0≤C) (relative : Bool)
    (mT : ∀ i, Measurable (S.covError relative i)) (mD : ∀ i, Measurable (S.drift i))
    (drift : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ S.drift i h} ≤ p)
    (t e p : ℝ) (ht : 0<t) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | e < (s.κ i h).real {w | t ≤ S.covError relative i (h,w)}} ≤ p ∧
      ((s.μ i ⊗ₘ s.κ i).map (S.covError relative i)).real (Ici t) ≤ e :=
  BlockPaper.paperJCovariance s hc hC relative S.drift mD drift _ mT
    (S.representsCovError relative) t e p ht he hp

end
end GenericML.ObservedBlocks.Study
