import RelaxedFiberGeometry
import RelaxedSelectionRegion

open Set
open scoped ContDiff
open DRSelection.Classification DRSelection.Observed
namespace DRSelection.Relaxed

/-- The observable cells determine both the geometry of each fiber and the
sharp joint and marginal regions under each relaxation in Theorem A.1. -/
theorem relaxed_identification (p q : Bool → ℝ) (hp : ∀ z, p z ∈ Ioo (0:ℝ) 1)
    (hq : ∀ z, q z ∈ Icc 0 (p z)) (b : ℝ) :
    (∀ z, (cellSet (p z) (q z)).Nonempty) ∧
    (∀ z, q z ∈ Ioo (0:ℝ) (p z) → ∃ g : ℝ → ℝ,
      ContDiffOn ℝ ∞ g (scoreDomain (normalScore (p z)) (q z)) ∧
      ∀ m r, (r ∈ Ioo (-1:ℝ) 1 ∧ (Score.finite m,r) ∈ cellSet (p z) (q z)) ↔
        m ∈ scoreDomain (normalScore (p z)) (q z) ∧ r = g m) ∧
    (∀ z s r, |r| < 1 →
      (((s,r) ∈ cellSet (p z) 0 ↔ s = .bottom) ∧
        ((s,r) ∈ cellSet (p z) (p z) ↔ s = .top))) ∧
    attainable p q (fun _ => True) = equationRegion p q ∧
    attainable p q (band b) = equationRegion p q ∩ {x | band b x.2} ∧
    attainable p q positive = equationRegion p q ∩ {x | positive x.2} ∧
    (∀ restriction, {s | ∃ r, (s,r) ∈ attainable p q restriction}
      = Prod.fst '' (equationRegion p q ∩ {x | restriction x.2})) := by
  obtain ⟨r0,r1,rpos⟩ := identified_regions p q hp b
  refine ⟨fun z => cell_nonempty (hp z) (hq z),?_,?_,r0,r1,rpos,identified_score_region p q hp⟩
  · intro z hz
    obtain ⟨_,_,g,hg,eq⟩ := interior_fiber_graph (normalScore (p z)) (q z)
      (by rwa [normalScore_spec (hp z)])
    refine ⟨g,hg,fun m r => ?_⟩
    rw [←eq m r]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun ⟨hr,e⟩ => ⟨hr,⟨hr.1.le,hr.2.le⟩,e⟩⟩
  · intro z s r hr
    have h := saturated_open_fibers s (normalScore (p z)) r hr
    rw [normalScore_spec (hp z)] at h
    have hcc : r ∈ Icc (-1:ℝ) 1 := ⟨(abs_lt.mp hr).1.le,(abs_lt.mp hr).2.le⟩
    simpa [cellSet,hcc.1,hcc.2] using h

end DRSelection.Relaxed
