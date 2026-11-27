import FiniteThresholdJacobian
import PointwiseScoreFCLT

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.Fit DRSelection.Model DRSelection.StochasticZ DRSelection.JointScore
open scoped Topology
noncomputable section
namespace DRSelection.FiniteThreshold
variable {d m k : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]

noncomputable def jacobian (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ)
    (A : Fin m → Fin 3 → Fin k → Fin d → ℝ) (a : Fin m → Fin 3 → Fin k → ℝ)
    (s : Fin m → Stage) (dir : Fin m → Vec d) (reg : Z → Vec k) (y : Fin m → ℝ) (θ : Vec d) :
    Matrix (Fin m) (Fin d) ℝ :=
  fun i j => ∫ w, row (D:=D) (Y:=Y) A a s (fun l => [Pi.single j 1,dir l]) reg y θ i w ∂P

noncomputable def sampleJacobian (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ)
    (A : Fin m → Fin 3 → Fin k → Fin d → ℝ) (a : Fin m → Fin 3 → Fin k → ℝ)
    (s : Fin m → Stage) (dir : Fin m → Vec d) (reg : Z → Vec k) (y : Fin m → ℝ) (p : ℕ × O) (x : Vec d) :
    Matrix (Fin m) (Fin d) ℝ := fun i j => DRSelection.FCLT.BracketULLN.average X
      (row (D:=D) (Y:=Y) A a s (fun l => [Pi.single j 1,dir l]) reg y x i) p.1 p.2

theorem model_segment_error (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin m → Fin 3 → Fin k → Fin d → ℝ) (a : Fin m → Fin 3 → Fin k → ℝ)
    (s : Fin m → Stage) (dir : Fin m → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S) (y : Fin m → ℝ) (θ : Vec d) (bx : InBox θ)
    (fit : ℕ × O → Vec d) (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ)) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    ∃ e : ℕ × O → ℝ, (∀ p, 0 ≤ e p) ∧ Tendsto e l (𝓝 0) ∧
      ∀ᶠ p in l, ∀ x ∈ segment ℝ θ (fit p), ∀ i j,
        |sampleJacobian X D Y A a s dir reg y p x i j - jacobian P D Y A a s dir reg y θ i j| ≤ e p :=
  finite_segment_error μ P X mx ind law D hD Y hY _
    (fun i j => regular_likelihood_entries (A i) (a i) (s i) [Pi.single j 1,dir i] reg mr S hS supp) y θ bx fit fbox con

local instance {j l : ℕ} : MetricSpace (Matrix (Fin j) (Fin l) ℝ) :=
  inferInstanceAs (MetricSpace (Fin j → Fin l → ℝ))

theorem finite_matrix_fit_inverse (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin d → Fin 3 → Fin k → Fin d → ℝ) (a : Fin d → Fin 3 → Fin k → ℝ)
    (s : Fin d → Stage) (dir : Fin d → Vec d) (reg : Z → Vec k) (mr : Measurable reg)
    (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S) (y : Fin d → ℝ) (θ : Vec d) (bx : InBox θ)
    (fit : ℕ × O → Vec d) (fbox : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), InBox (fit p))
    (con : Tendsto fit (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 θ))
    (det : (jacobian P D Y A a s dir reg y θ).det ≠ 0) :
    Tendsto (fun p => (sampleJacobian X D Y A a s dir reg y p (fit p))⁻¹)
      (outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)) (𝓝 ((jacobian P D Y A a s dir reg y θ)⁻¹)) := by
  obtain ⟨e,_,lim,bound⟩ := model_segment_error μ P X mx ind law D hD Y hY A a s dir reg mr S hS supp y θ bx fit fbox con
  have H : ContinuousAt Ring.inverse (jacobian P D Y A a s dir reg y θ).det := by
    convert continuousAt_inv₀ det using 1
    exact funext Ring.inverse_eq_inv
  apply (continuousAt_matrix_inv _ H).tendsto.comp
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [lim.eventually_lt_const hδ,bound] with p hp hb
  exact (dist_pi_lt_iff hδ).mpr (fun i => (dist_pi_lt_iff hδ).mpr (fun j =>
    (hb (fit p) (right_mem_segment ℝ θ (fit p)) i j).trans_lt hp))

end DRSelection.FiniteThreshold
