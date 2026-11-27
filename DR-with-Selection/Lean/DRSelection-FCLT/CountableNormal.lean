import Mathlib.Probability.ProductMeasure
import GridGaussianLaw

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
noncomputable section
namespace DRSelection.CountableGaussian

/-- All finite projections use the same sequence of standard normal coordinates. -/
noncomputable def draws : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

noncomputable instance draws_probability : IsProbabilityMeasure draws := by
  unfold draws
  infer_instance

theorem normal_event (i : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    draws ((fun x : ℕ → ℝ => x i) ⁻¹' A) = gaussianReal 0 1 A := by
  have he : (fun x : ℕ → ℝ => x i) ⁻¹' A = Set.pi (↑({i} : Finset ℕ) : Set ℕ) (fun _ => A) := by
    ext x
    simp
  rw [he]
  exact (Measure.infinitePi_pi (μ := fun _ : ℕ => gaussianReal 0 1) (s := {i}) (t := fun _ => A) (fun _ _ => hA)).trans (by simp)

theorem normal_coordinate (i : ℕ) : draws.map (fun x => x i) = gaussianReal 0 1 := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA,normal_event i A hA]

theorem independent_coordinates : iIndepFun (fun i (x : ℕ → ℝ) => x i) draws := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  have he : (⋂ i ∈ s, (fun x : ℕ → ℝ => x i) ⁻¹' A i) = Set.pi (↑s : Set ℕ) A := by
    ext x
    simp
  rw [he]
  apply (Measure.infinitePi_pi (μ := fun _ : ℕ => gaussianReal 0 1) (s := s) (t := A) hA).trans
  exact Finset.prod_congr rfl (fun i hi => (normal_event i _ (hA i hi)).symm)

end DRSelection.CountableGaussian
