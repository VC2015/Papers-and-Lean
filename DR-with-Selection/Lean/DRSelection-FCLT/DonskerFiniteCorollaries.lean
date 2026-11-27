import DonskerFiniteTransfer
import DonskerFiniteOracle
import DonskerFiniteFeasible
import DonskerNetCanonical
import FiniteMaximizerLaw

/-! Corollaries D.1–D.2 at a fixed finite set of cutoffs, including atoms.
The covariate class is indexed by the paper's full class, and its ordinary
Donsker limit is stated on canonical iid draws. -/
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

/-- The two-step likelihood maximizers on a finite cutoff set and the signed
empirical covariate measure have a common functional delta-method limit
under ordinary sampling and the feasible Gaussian multiplier bootstrap. -/
theorem finite_maximizer_donsker_delta (μ : ProbabilityMeasure O) (P : Measure Z) [IsProbabilityMeasure P]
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
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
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
    let mb := fun N o z => classWeightDraw (fun i : Fin N => m (X i.val o).1) (w N) z
    let data := fun (N : ℕ) o => (Real.sqrt N • (fitted (N,o)-β), em N o)
    let boot := fun N o z => (fittedUpdate X D Y B b st v reg η fitted o (w N) z, mb N o z)
    ∃ ν : ProbabilityMeasure (Vec (r+n*q) × (I →ᵇ ℝ)),
      IsTightMeasureSet {(ν : Measure (Vec (r+n*q) × (I →ᵇ ℝ)))} ∧ (ν : Measure (Vec (r+n*q) × (I →ᵇ ℝ))).map Prod.snd = (νB : Measure (I →ᵇ ℝ)) ∧
      (∀ h : (Vec (r+n*q) × (I →ᵇ ℝ)) →ᵇ ℝ, Tendsto (fun N => OuterWeak.upper μ (fun o =>
        h (scaledGridSum (fun i => jointRow (P ⊗ₘ κ) ψ ∘ X i) N o, em N o))) atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) ∧
      VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun N o => lawGap (Q N) (fun z =>
        (finiteScoreDraw X (fun _ : Unit => ψ) () o (w N) z, mb N o z)) ν) ∧
      (Tendsto (fun N => (μ : Measure O) {o | x + t N • data N o ∉ domain}) atTop (𝓝 0) →
      let γ := ((ν : Measure _).map (lin.prodMap (ContinuousLinearMap.id ℝ (I →ᵇ ℝ)))).map L
      (∀ h : F →ᵇ ℝ,
        Tendsto (fun N => OuterWeak.upper μ (fun o => h (change f x (t N) (data N o)))) atTop (𝓝 (∫ z, h z ∂γ)) ∧
        Tendsto (fun N => OuterWeak.lower μ (fun o => h (change f x (t N) (data N o)))) atTop (𝓝 (∫ z, h z ∂γ))) ∧
      (VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun N o => (Q N).real
        {z | x + t N • data N o + t N • boot N o z ∉ domain}) →
      VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun N o =>
        lawGap (Q N) (fun z => change f (x+t N • data N o) (t N) (boot N o z)) γ))) := by
  intro β fitted B b st v η H lin ψ M x t em mb data boot
  obtain ⟨box,con,center,roots,det⟩ := finite_maximizer_equations μ P κ X mx ind law D hD Y hY
    reg mr S hS supp ref y A a hz π θ K₁ K₂ hk₁ box₁ in₁ hk₂ box₂ in₂ h₁ cells ident πhat fit admit opt₁ opt₂ h₂
  have bx := stack_inBox π θ (box₁ _ (interior_subset in₁)) (fun u => box₂ _ (interior_subset (in₂ u)))
  let raw := fun N o => (scaledGridSum (fun i => jointRow (P ⊗ₘ κ) ψ ∘ X i) N o, em N o)
  let rawB := fun N o z => (finiteScoreDraw X (fun _ : Unit => ψ) () o (w N) z, mb N o z)
  have pres : MeasurePreserving Prod.fst (P ⊗ₘ κ) P := ⟨measurable_fst, Measure.fst_compProd P κ⟩
  obtain ⟨ν,tight,marginal,ordinary,mult⟩ := finite_score_donsker_union μ (P ⊗ₘ κ) X mx ind law ψ
    (row_measurable D hD Y hY B b st _ reg mr η β)
    (row_memLp (P ⊗ₘ κ) D hD Y hY B b st _ reg mr S hS supp η β bx)
    P Prod.fst pres m mm lp bounded νB tightB Q w hw hi hN hj
  refine ⟨ν,tight,marginal,ordinary,mult,?_⟩
  have ord := (finite_fitted_asymptotics μ (P ⊗ₘ κ) X mx ind law D hD Y hY B b st v reg mr S hS supp
    η β bx fitted box con center roots det).1
  have rep (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun N => (μ : Measure O) {o | ε ≤ dist (lin (raw N o).1) (data N o).1}) atTop (𝓝 0) := by
    have h := outer_norm_tails μ (fun N o => (data N o).1 + matrixPathMap (fun i j => H⁻¹ i j) (raw N o).1) ord hε
    have eq (N o) : dist (lin (raw N o).1) (data N o).1 =
        ‖(data N o).1 + matrixPathMap (fun i j => H⁻¹ i j) (raw N o).1‖ := by
      rw [dist_comm,dist_eq_norm]
      simp [lin]
    simpa only [eq] using h
  have repB := finite_bootstrap_same_draw (μ : Measure O) (P ⊗ₘ κ) X mx ind law D hD Y hY B b st v reg mr S hS supp
    η β bx fitted box con det Q w hw hi hN
  have mSections (N : ℕ) (o : O) : Measurable (rawB N o) ∧ Measurable (boot N o) := by
    let aW := fun i (z : Fin N → ℝ) => z i
    have cw : Continuous (classWeightDraw (fun i : Fin N => m (X i.val o).1) aW) := by
      unfold classWeightDraw aW
      fun_prop
    have cs (u : Vec (r+n*q)) : Continuous (finiteScoreDraw X
        (row (D:=D) (Y:=Y) B b st (fun j => [v j]) reg η) u o aW) := by
      apply continuous_pi
      intro j
      unfold finiteScoreDraw DRSelection.Inference.increment aW
      fun_prop
    have cf : Continuous (fittedUpdate X D Y B b st v reg η fitted o aW) := by
      exact ((matrixPathMap _).continuous.comp (cs _)).neg
    exact ⟨((cs β).prodMk cw).measurable.comp (measurable_pi_lambda _ (hw N)),
      (cf.prodMk cw).measurable.comp (measurable_pi_lambda _ (hw N))⟩
  have lawB : ν.map continuous_snd.measurable.aemeasurable = νB := ProbabilityMeasure.toMeasure_injective marginal
  have tang : TightIn (ν.map continuous_snd.measurable.aemeasurable)
      (uniformIndexPaths (fun i j => Real.sqrt (∫ z, (m z i - m z j)^2 ∂P))) := by
    rw [lawB]
    apply canonical_covariates_tightIn P m mm lp (canonicalCovariateProcess m M) _ νB tightB hj
    intro N z i
    simp [canonicalCovariateProcess, BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.sub_apply, M, populationClass_apply]
  exact finite_fitted_joint_delta μ Q raw rawB ν ordinary mult (fun N o => (mSections N o).1) lin
    (fun N o => (data N o).1) (fun N o z => (boot N o z).1) rep repB (fun N o => (mSections N o).2)
    _ tang f mf x deriv

end DRSelection.FiniteThreshold
