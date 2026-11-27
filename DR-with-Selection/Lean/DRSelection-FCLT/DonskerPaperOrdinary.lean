import DonskerPaperProduct
import DonskerOrdinaryCorollary

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Bootstrap DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.GaussianDyadic DRSelection.JointBootstrap DRSelection.JointScore DRSelection.TwoStep
open DRSelection.IntervalDR DRSelection.TwoClass DRSelection.HadamardDelta DRSelection.Fit
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR
set_option maxHeartbeats 800000

variable {Ω Z W I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ} 
  [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

/-- For the ordinary functional limit the first-stage parameter is the
single fitted selection vector. The admissibility condition concerns
only the ordinary empirical parameter. -/
theorem fitted_paper_donsker_ordinary (s : Design μ P κ r q k) (e : Estimator s)
    (m : Z → (I →ᵇ ℝ)) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (canonicalCovariateProcess m (populationClass P m bounded) n x)))
      atTop (𝓝 (∫ z, h z ∂(νB : Measure _))))
    (anchor : Time) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : PaperState r q I → F) {D : Set (PaperState r q I)} {L : PaperState r q I →L[ℝ] F}
    (deriv : HasTangentialDeriv f D
      (((univ : Set (Fin r → ℝ)) ×ˢ range (vectorEmbed q)) ×ˢ uniformIndexPaths (fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P)))
      ((s.π,chartPaths s.θ),populationClass P m bounded) L) :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      let M := populationClass P m bounded
      let x : PaperState r q I := ((s.π,chartPaths s.θ),M)
      let A := paperParameters r q I anchor
      let base := fun n o => A (estimatedChange s e n o, empiricalClass s m M n o)
      let J := (embeddedMatrixOp (-(inversePathField H hn))).prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ))
      ∃ ν : ProbabilityMeasure (ClassState (r+q) I),
      (∀ h : ClassState (r+q) I →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h
        (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m M n o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      (Tendsto (fun (n : ℕ) => (μ : Measure Ω) {o | x+(Real.sqrt n)⁻¹ • base n o ∉ D}) atTop (𝓝 0) →
      let target := ((ν : Measure (ClassState (r+q) I)).map J).map (L.comp A)
      ∀ h : F →ᵇ ℝ, Tendsto (fun (n : ℕ) => OuterWeak.upper μ (fun o => h (change f x (Real.sqrt n)⁻¹ (base n o))))
        atTop (𝓝 (∫ z, h z ∂target)) ∧
      Tendsto (fun (n : ℕ) => OuterWeak.lower μ (fun o => h (change f x (Real.sqrt n)⁻¹ (base n o))))
        atTop (𝓝 (∫ z, h z ∂target))) := by
  let A := paperParameters r q I anchor
  let M := populationClass P m bounded
  have hx : A (chartPaths s.truth,M) = ((s.π,chartPaths s.θ),M) :=
    paperParameters_chart anchor s.π s.θ M
  have hd := paper_tangential_deriv (x := (chartPaths s.truth,M)) anchor
    (fun i j => Real.sqrt (∫ z, (m z i-m z j)^2 ∂P)) (by rw [hx]; exact deriv)
  obtain ⟨G,H,hn,g,h,rest⟩ := fitted_interval_donsker_ordinary s e m meas lp bounded νB tightB hj
    (f ∘ A) hd
  refine ⟨G,H,hn,g,h,?_⟩
  dsimp only at rest ⊢
  obtain ⟨ν,hX,transfer⟩ := rest
  refine ⟨ν,hX,?_⟩
  intro dom
  dsimp only [A,M] at hx
  have answer := transfer (by simpa only [mem_preimage,map_add,map_smul,hx] using dom)
  simpa only [change_precomp_linear,A,hx] using answer

end DRSelection.IntervalDR
