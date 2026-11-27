import DonskerFiniteCorollaries

/-! Ordinary finite-cutoff functional central limit theorem. Both the
inputs and the output belong to the sampling experiment. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.Fit DRSelection.Model DRSelection.JointScore DRSelection.CLT
open DRSelection.HadamardDelta DRSelection.Bootstrap DRSelection.TwoClass DRSelection.StochasticZ
open DRSelection.IntervalDR DRSelection.TwoStep
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.FiniteThreshold
set_option maxHeartbeats 800000

variable {r q n k : ℕ} {Z W O I F : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
  [MeasurableSpace (Vec (r+n*q) × (I →ᵇ ℝ))] [BorelSpace (Vec (r+n*q) × (I →ᵇ ℝ))]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Delta-method sampling limit for the actual finite-threshold likelihood
maximizers. No bootstrap law, multipliers, or bootstrap-domain hypothesis
are required from the caller. -/
theorem finite_maximizer_donsker_ordinary (μ : ProbabilityMeasure O) (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (X : ℕ → O → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X (μ : Measure O)) (law : ∀ i, (μ : Measure O).map (X i) = P ⊗ₘ κ)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (ref : Fin n) (y : Fin n → ℝ) (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (π : Vec r) (θ : Fin n → Vec q)
    (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (hk₁ : IsCompact K₁) (box₁ : ∀ x ∈ K₁, InBox x) (in₁ : π ∈ interior K₁)
    (hk₂ : IsCompact K₂) (box₂ : ∀ x ∈ K₂, InBox x) (in₂ : ∀ t, θ t ∈ interior K₂)
    (h₁ : Matrix.det (fun i j => cutoffPopulation (P ⊗ₘ κ) (selectionDesign r q A) a .selection
      [Pi.single j 1,Pi.single i 1] reg D Y (y ref) π) ≠ 0)
    (cells : ∀ t, CorrectCells P κ D Y (y t) (fun z => indices A a (Fin.append π (θ t),reg z)))
    (ident : ∀ t x, x ∈ chartSet K₁ K₂ → (∀ i, cutoffPopulation (P ⊗ₘ κ) A a (chartStage r q i)
      [Pi.single i 1] reg D Y (y t) x = 0) → x = Fin.append π (θ t))
    (πhat : ℕ × O → Vec r) (fit : ℕ × O → Fin n → Vec q)
    (admit : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure),
       πhat p ∈ K₁ ∧ ∀ t, fit p t ∈ K₂)
    (opt₁ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure),
       IsMaxOn (cutoffEmpirical (selectionDesign r q A) a .selection [] reg D Y X p (y ref)) K₁ (πhat p))
    (opt₂ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure), ∀ t,
      IsMaxOn (fun x => cutoffEmpirical A a .outcome [] reg D Y X p (y t) (Fin.append (πhat p) x)) K₂ (fit p t))
    (h₂ : ∀ t, (cutoffH₂ (P ⊗ₘ κ) A a reg D Y (y t) π (θ t)).det ≠ 0)
    (m : Z → I →ᵇ ℝ) (mm : ∀ i, Measurable (fun z => m z i)) (lp : ∀ i, MemLp (fun z => m z i) 2 P)
    (bounded : ∃ C : ℝ, ∀ i, ‖∫ z, m z i ∂P‖ ≤ C)
    (νB : ProbabilityMeasure (I →ᵇ ℝ)) (tightB : IsTightMeasureSet {(νB : Measure (I →ᵇ ℝ))})
    (hj : ∀ h : (I →ᵇ ℝ) →ᵇ ℝ, Tendsto (fun N => OuterWeak.upper (Measure.pi (fun _ : Fin N => P))
      (fun z => h (canonicalCovariateProcess m (populationClass P m bounded) N z))) atTop
      (𝓝 (∫ z, h z ∂(νB : Measure _))))
    (f : Vec (r+n*q) × (I →ᵇ ℝ) → F) (mf : Measurable f)
    {domain : Set (Vec (r+n*q) × (I →ᵇ ℝ))} {L : (Vec (r+n*q) × (I →ᵇ ℝ)) →L[ℝ] F}
    (deriv : HasTangentialDeriv f domain (univ ×ˢ uniformIndexPaths (fun i j =>
      Real.sqrt (∫ z, (m z i-m z j)^2 ∂P))) (stack π θ, populationClass P m bounded) L) :
    let β := stack π θ
    let fitted := fun p => stack (πhat p) (fit p)
    let B := stackDesign ref A
    let b := fun _ : Fin (r+n*q) => a
    let st := stackStage r q ref
    let v := fun i : Fin (r+n*q) => (Pi.single i 1 : Vec (r+n*q))
    let η := stackCut r q ref y
    let H := jacobian (P ⊗ₘ κ) D Y B b st v reg η β
    let lin := -matrixPathMap (fun i j => H⁻¹ i j)
    let ψ := row (D:=D) (Y:=Y) B b st (fun j => [v j]) reg η β
    let M := populationClass P m bounded
    let x := (β,M)
    let t := fun N : ℕ => (Real.sqrt N)⁻¹
    let em := fun N o => canonicalCovariateProcess m M N (fun i => (X i.val o).1)
    let data := fun (N : ℕ) o => (Real.sqrt N • (fitted (N,o)-β), em N o)
    ∃ ν : ProbabilityMeasure (Vec (r+n*q) × (I →ᵇ ℝ)),
      IsTightMeasureSet {(ν : Measure (Vec (r+n*q) × (I →ᵇ ℝ)))} ∧ (ν : Measure (Vec (r+n*q) × (I →ᵇ ℝ))).map Prod.snd = (νB : Measure (I →ᵇ ℝ)) ∧
      (∀ h : (Vec (r+n*q) × (I →ᵇ ℝ)) →ᵇ ℝ, Tendsto (fun N => OuterWeak.upper μ (fun o =>
        h (scaledGridSum (fun i => jointRow (P ⊗ₘ κ) ψ ∘ X i) N o, em N o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      (Tendsto (fun N => (μ : Measure O) {o | x + t N • data N o ∉ domain}) atTop (𝓝 0) →
      let γ := ((ν : Measure _).map (lin.prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ)))).map L
      (∀ h : F →ᵇ ℝ,
        Tendsto (fun N => OuterWeak.upper μ (fun o => h (change f x (t N) (data N o)))) atTop (𝓝 (∫ z, h z ∂γ)) ∧
        Tendsto (fun N => OuterWeak.lower μ (fun o => h (change f x (t N) (data N o)))) atTop (𝓝 (∫ z, h z ∂γ)))) := by
  intro β fitted B b st v η H lin ψ M x t em data
  let Q := fun (n : ℕ) => Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let w := fun (n : ℕ) (i : Fin n) (z : Fin n → ℝ) => z i
  have mw (n : ℕ) (i : Fin n) : Measurable (w n i) := measurable_pi_apply i
  have wi (n : ℕ) : iIndepFun (w n) (Q n) := DRSelection.Empirical.iid_coordinate_independent _ _
  have wn (n : ℕ) (i : Fin n) : (Q n).map (w n i) = gaussianReal 0 1 :=
    DRSelection.Empirical.iid_coordinate_law _ _
  obtain ⟨ν,tight,marg,ordinary,_,delta⟩ := finite_maximizer_donsker_delta μ P κ X mx ind law D hD Y hY
    reg mr S hS supp ref y A a hz π θ K₁ K₂ hk₁ box₁ in₁ hk₂ box₂ in₂ h₁ cells ident πhat fit admit opt₁ opt₂ h₂
    Q w mw wi wn m mm lp bounded νB tightB hj f mf deriv
  exact ⟨ν,tight,marg,ordinary,fun dom => (delta dom).1⟩

end DRSelection.FiniteThreshold
