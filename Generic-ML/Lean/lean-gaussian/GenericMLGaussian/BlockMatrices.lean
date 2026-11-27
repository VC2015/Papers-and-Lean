import GenericMLGaussian.BlockScoreDefinitions
import GenericMLGaussian.MatrixStudentization
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Sample and population Gram and score matrices for Appendix J. -/
open MeasureTheory ProbabilityTheory Finset Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise
namespace GenericML.BlockSandwich
open GenericML.MatrixStudentization
noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d g : ℕ} {Ω : Type*} [MeasurableSpace Ω]

scoped instance matMeasurable (d : ℕ) : MeasurableSpace (Mat d) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

open scoped GenericML.BlockSandwich

def opSize (A : Mat d) : ℝ := ‖toEuclideanCLM (𝕜:=ℝ) A‖
def outer (u : Vec d) : Mat d := fun a b => u a * u b
def empGram (K : Fin g → Ω → Mat d) (ω : Ω) : Mat d :=
  fun a b => (∑ i, K i ω a b)/(g:ℝ)
def popGram (P : Measure Ω) (K : Fin g → Ω → Mat d) : Mat d :=
  fun a b => (∑ i, ∫ ω, K i ω a b ∂P)/(g:ℝ)
def rawMeat (U : Fin g → Ω → Vec d) := empGram (fun i ω => outer (U i ω))
def popMeat (P : Measure Ω) (U : Fin g → Ω → Vec d) := popGram P (fun i ω => outer (U i ω))
def fittedMeat (K : Fin g → Ω → Mat d) (U : Fin g → Ω → Vec d) (Δ : Ω → Vec d) :=
  rawMeat (fun i ω => U i ω - toEuclideanCLM (𝕜:=ℝ) (K i ω) (Δ ω))
theorem coord_le (x : Vec d) (a : Fin d) : |x a| ≤ ‖x‖ := PiLp.norm_apply_le x a

theorem entry_le_opSize (A : Mat d) (a b : Fin d) : |A a b| ≤ opSize A := by
  let e : Vec d := PiLp.single 2 b 1
  have hb := (coord_le (toEuclideanCLM (𝕜:=ℝ) A e) a).trans
    ((toEuclideanCLM (𝕜:=ℝ) A).le_opNorm e)
  have he : ‖e‖ = 1 := by simp [e]
  have hval : (toEuclideanCLM (𝕜:=ℝ) A e) a = A a b := by
    change (A *ᵥ Pi.single b 1) a = A a b
    simp only [mulVec_single_one, col_apply]
  simpa only [hval,he,mul_one,opSize] using hb


end
end GenericML.BlockSandwich
