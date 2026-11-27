import FittedHessianField

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.StochasticZ
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d r s : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]

abbrev BlockCells (m n d : ℕ) (Z : Type*) := Fin m → Fin n → Fin 3 → (Fin d → ℝ) → Z → ℝ
local instance {j l : ℕ} : MetricSpace (Matrix (Fin j) (Fin l) ℝ) :=
  inferInstanceAs (MetricSpace (Fin j → Fin l → ℝ))

noncomputable def populationBlock {m n : ℕ} (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ)
    (c : BlockCells m n d Z) (θ : Interval → Fin d → ℝ) (t : Interval) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => population P D Y (c i j) t (θ t)

noncomputable def empiricalBlock {m n : ℕ} (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (c : BlockCells m n d Z) (fit : ℕ × O → Interval → Fin d → ℝ) (p : ℕ × O) (t : Interval) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => empiricalCell X D Y (c i j) p t (fit p t)

/-- The two-step covariance and multiplier corrections use both inverse
Hessians and the un-inverted cross derivative. All three converge jointly
for the same fitted curves and the same sample. -/
theorem fitted_block_convergence (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)
    (h : BlockCells r r d Z) (cross : BlockCells s r d Z) (j : BlockCells s s d Z)
    (rh : ∀ a b, CellRegular (h a b)) (rc : ∀ a b, CellRegular (cross a b))
    (rj : ∀ a b, CellRegular (j a b))
    (θ : Interval → Fin d → ℝ) (box : ∀ t, InBox (θ t)) (ct : Continuous θ)
    (fit : ℕ × O → Interval → Fin d → ℝ)
    (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), ∀ t, InBox (fit p t))
    (con : TendstoUniformly fit θ (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)))
    (h₁ : ∀ t, (populationBlock P D Y h θ t).det ≠ 0)
    (h₂ : ∀ t, (populationBlock P D Y j θ t).det ≠ 0) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    (∀ᶠ p in l, ∀ t, (empiricalBlock X D Y h fit p t).det ≠ 0 ∧ (empiricalBlock X D Y j fit p t).det ≠ 0) ∧
    TendstoUniformly (fun p t => (empiricalBlock X D Y h fit p t)⁻¹)
      (fun t => (populationBlock P D Y h θ t)⁻¹) l ∧
    TendstoUniformly (empiricalBlock X D Y cross fit) (populationBlock P D Y cross θ) l ∧
    TendstoUniformly (fun p t => (empiricalBlock X D Y j fit p t)⁻¹)
      (fun t => (populationBlock P D Y j θ t)⁻¹) l := by
  obtain ⟨good₁,inv₁⟩ := fitted_hessian_inverse μ P X D Y data h rh θ box ct fit fbox con h₁
  obtain ⟨good₂,inv₂⟩ := fitted_hessian_inverse μ P X D Y data j rj θ box ct fit fbox con h₂
  refine ⟨?_,inv₁,fitted_matrix_converges μ P X D Y data cross rc θ box fit fbox con,inv₂⟩
  filter_upwards [good₁,good₂] with p hp hq t
  exact ⟨hp t,hq t⟩

end DRSelection.Fit
