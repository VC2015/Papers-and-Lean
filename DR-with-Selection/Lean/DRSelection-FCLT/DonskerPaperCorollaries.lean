import DonskerPaperProduct
import DonskerUnionCorollaries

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
  {r q k : ℕ} [MeasurableSpace (PaperState r q I)] [BorelSpace (PaperState r q I)]
  [MeasurableSpace (ClassState (r+q) I)] [BorelSpace (ClassState (r+q) I)]

/-- The fitted ordinary and bootstrap statistics act on the paper's
finite-dimensional selection parameter, its outcome coefficient curve, and
the covariate distribution. A single tangential derivative in these
arguments transforms both limits. -/
theorem fitted_paper_donsker_delta (s : Design μ P κ r q k) (e : Estimator s)
    (m : Z → (I →ᵇ ℝ)) (meas : ∀ i, Measurable (fun z => m z i))
    (lp : ∀ i, MemLp (fun z => m z i) 2 P) (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper (Measure.pi (fun _ : Fin n => P))
      (fun x => h (canonicalCovariateProcess m (populationClass P m bounded) n x)))
      atTop (𝓝 (∫ z, h z ∂(νB : Measure _))))
    (anchor : Time) {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : PaperState r q I → F) (mf : Measurable f)
    {D : Set (PaperState r q I)} {L : PaperState r q I →L[ℝ] F}
    (deriv : HasTangentialDeriv f D
      (((univ : Set (Fin r → ℝ)) ×ˢ range (vectorEmbed q)) ×ˢ (uniformIndexPaths (fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P))))
      ((s.π,chartPaths s.θ),populationClass P m bounded) L) :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      let M := populationClass P m bounded
      let x : PaperState r q I := ((s.π,chartPaths s.θ),M)
      let A := paperParameters r q I anchor
      let t := fun n : ℕ => (Real.sqrt n)⁻¹
      let X := fun n o => (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m M n o)
      let ZB := fun n o v => (oracleStack G s.X o (w n) v, multiplierClass s m (w n) o v)
      let base := fun n o => A (estimatedChange s e n o, empiricalClass s m M n o)
      let B := fun n o v => A (multiplierChange s e (w n) o v, multiplierClass s m (w n) o v)
      let J := (embeddedMatrixOp (-(inversePathField H hn))).prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ))
      ∃ ν : ProbabilityMeasure (ClassState (r+q) I), IsTightMeasureSet {(ν : Measure (ClassState (r+q) I))} ∧
      (ν : Measure (ClassState (r+q) I)).map Prod.snd = (νB : Measure (I →ᵇ ℝ)) ∧
      (∀ h : ClassState (r+q) I →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (X n o)))
        atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n) (ZB n o) (ν : Measure _)) ∧
      (Tendsto (fun n => (μ : Measure Ω) {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => (Q n).real
        {v | x+t n • base n o+t n • B n o v ∉ D}) →
      let target := ((ν : Measure (ClassState (r+q) I)).map J).map (L.comp A)
      (∀ h : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target)) ∧ Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o))))
        atTop (𝓝 (∫ z, h z ∂target))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o =>
        lawGap (Q n) (fun v => change f (x+t n • base n o) (t n) (B n o v)) target)) := by
  let A := paperParameters r q I anchor
  let M := populationClass P m bounded
  have hx : A (chartPaths s.truth,M) = ((s.π,chartPaths s.θ),M) :=
    paperParameters_chart anchor s.π s.θ M
  have hd := paper_tangential_deriv (x := (chartPaths s.truth,M)) anchor
    (fun i j => Real.sqrt (∫ z, (m z i-m z j)^2 ∂P)) (by rw [hx]; exact deriv)
  obtain ⟨G,H,hn,g,h,rest⟩ := fitted_interval_donsker_delta s e m meas lp bounded νB tightB hj
    Q w mw wi wn (f ∘ A) (mf.comp A.continuous.measurable) hd
  refine ⟨G,H,hn,g,h,?_⟩
  dsimp only at rest ⊢
  obtain ⟨ν,tight,marginal,hX,hZ,transfer⟩ := rest
  refine ⟨ν,tight,marginal,hX,hZ,?_⟩
  intro dom domB
  dsimp only [A,M] at hx
  have answer := transfer (by
    simpa only [mem_preimage,map_add,map_smul,hx] using dom) (by
    simpa only [mem_preimage,map_add,map_smul,hx] using domB)
  simpa only [change_precomp_linear,map_add,map_smul,A,hx] using answer

end DRSelection.IntervalDR
