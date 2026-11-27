import FiniteCommonFCLT
import FiniteLikelihoodStack
import FiniteCutoffFit
import FiniteChartJacobian

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.Fit DRSelection.Model DRSelection.StochasticZ DRSelection.JointScore DRSelection.Bootstrap DRSelection.OuterWeak
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.FiniteThreshold
variable {r q n k d : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

omit [MeasurableSpace Z] [MeasurableSpace W] in
private theorem selection_threshold_eq (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (u v : ℝ) (x : Vec d) :
    observedEntry A a .selection dirs reg D Y u x = observedEntry A a .selection dirs reg D Y v x := by
  classical
  have eq : likelihoodEntry A a .selection dirs 0 = likelihoodEntry A a .selection dirs 1 := by
    unfold likelihoodEntry
    congr 1
  funext w
  by_cases hd : w.2 ∈ D <;> by_cases hu : Y w.2 ≤ u <;> by_cases hv : Y w.2 ≤ v <;>
    simp [observedEntry,DRSelection.ScoreIncrements.score,hd,hu,hv,eq]

/-- The shared finite-sample and multiplier limit law is the pushforward of
the joint score Gaussian distribution by minus the inverse population
Jacobian. Both the Gaussian covariance and the feasible update use all
coordinates simultaneously. -/
noncomputable def StackedFiniteLimit (μ : ProbabilityMeasure O) (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (ref : Fin n) (y : Fin n → ℝ) (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (π : Vec r) (θ : Fin n → Vec q) (bx : InBox (stack π θ))
    (πhat : ℕ × O → Vec r) (fit : ℕ × O → Fin n → Vec q)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) (w : ∀ n, Fin n → V n → ℝ) : Prop :=
  let B := stackDesign ref A
  let b := fun _ : Fin (r+n*q) => a
  let s := stackStage r q ref
  let v := fun i : Fin (r+n*q) => (Pi.single i 1 : Vec (r+n*q))
  let η := stackCut r q ref y
  let truth := stack π θ
  let fitted := fun p => stack (πhat p) (fit p)
  let ψ := row (D:=D) (Y:=Y) B b s (fun j => [v j]) reg η truth
  let ν := jointGridLaw P ψ (row_measurable D hD Y hY B b s _ reg mr η truth)
    (row_memLp P D hD Y hY B b s _ reg mr S hS supp η truth bx)
  let H := jacobian P D Y B b s v reg η truth
  let γ := (ν : Measure _).map (-matrixPathMap (fun i j => H⁻¹ i j))
  let Z := fun (n : ℕ) o => Real.sqrt n • (fitted (n,o)-truth)
  (∀ g : Vec (r+n*q) →ᵇ ℝ,
    Tendsto (fun n => upper μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g z ∂γ)) ∧
    Tendsto (fun n => lower μ (fun o => g (Z n o))) atTop (𝓝 (∫ z, g z ∂γ))) ∧
  VanishesInOuterProbability (fun _ => (μ : Measure O)) (fun n o =>
    lawGap (Q n) (fittedUpdate X D Y B b s v reg η fitted o (w n)) γ)

/-- The two-stage likelihood maximizers give a consistent solution of the stacked
score equations. The population scores are centered, and their Jacobian is invertible. -/
theorem finite_maximizer_equations (μ : ProbabilityMeasure O) (P : Measure Z) [IsProbabilityMeasure P]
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
    (h₂ : ∀ t, (cutoffH₂ (P ⊗ₘ κ) A a reg D Y (y t) π (θ t)).det ≠ 0) :
    let B := stackDesign ref A
    let b := fun _ : Fin (r+n*q) => a
    let st := stackStage r q ref
    let v := fun i : Fin (r+n*q) => (Pi.single i 1 : Vec (r+n*q))
    let η := stackCut r q ref y
    let β := stack π θ
    let f := fun p => stack (πhat p) (fit p)
    let l := outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure)
    (∀ᶠ p in l, InBox (f p)) ∧ Tendsto f l (𝓝 β) ∧
    (∀ i, (∫ w, row (D:=D) (Y:=Y) B b st (fun j => [v j]) reg η β i w ∂(P ⊗ₘ κ)) = 0) ∧
    (∀ᶠ p in l, sampleScore X D Y B b st v reg η p.1 p.2 (f p) = 0) ∧
    (jacobian (P ⊗ₘ κ) D Y B b st v reg η β).det ≠ 0 := by
  have det := stacked_jacobian_nonsingular (P ⊗ₘ κ) D Y reg A a hz ref y π θ h₁ h₂
  let l := outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure)
  have raw (t : Fin n) := fixed_cutoff_argmax (μ : Measure O) P κ X mx ind law D hD Y hY (y t) reg mr S hS supp
    A a hz π (θ t) K₁ K₂ hk₁ box₁ in₁ hk₂ box₂ (in₂ t) (by
      convert h₁ using 2
      funext i j
      unfold cutoffPopulation
      rw [selection_threshold_eq _ _ _ _ _ _ (y t) (y ref)]) (cells t) (ident t)
    πhat (fun p => fit p t) (admit.mono (fun _ h => ⟨h.1,h.2 t⟩)) (by
      filter_upwards [opt₁] with p hp
      have eq : cutoffEmpirical (selectionDesign r q A) a .selection [] reg D Y X p (y t) =
          cutoffEmpirical (selectionDesign r q A) a .selection [] reg D Y X p (y ref) := by
        funext x
        unfold cutoffEmpirical
        rw [selection_threshold_eq _ _ _ _ _ _ (y t) (y ref)]
      rwa [eq]) (opt₂.mono (fun _ h => h t))
  let fitted := fun p => stack (πhat p) (fit p)
  have con : Tendsto fitted l (𝓝 (stack π θ)) := by
    apply stack_converges
    · apply tendsto_pi_nhds.mpr
      intro i
      simpa only [Fin.append_left] using tendsto_pi_nhds.mp (raw ref).1 (Fin.castAdd q i)
    · intro t
      apply tendsto_pi_nhds.mpr
      intro j
      simpa only [Fin.append_right] using tendsto_pi_nhds.mp (raw t).1 (Fin.natAdd r j)
  refine ⟨admit.mono (fun p h => stack_inBox _ _ (box₁ _ h.1) (fun t => box₂ _ (h.2 t))),
    con, ?_, ?_, det⟩
  · intro i
    rw [stack_row_eq]
    exact (raw _).2.2.1 _
  · filter_upwards [Filter.eventually_all.mpr (fun t => (raw t).2.2.2)] with p hp
    funext i
    change DRSelection.FCLT.BracketULLN.average X _ p.1 p.2 = 0
    rw [stack_row_eq]
    exact hp _ _

/-- Arbitrary fixed threshold values admit one joint limit for the actual
two-step maximum-likelihood estimates and their feasible Gaussian multiplier counterparts, with no
regularity of the outcome distribution at the cutoffs. -/
theorem finite_maximizer_law (μ : ProbabilityMeasure O) (P : Measure Z) [IsProbabilityMeasure P]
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
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    StackedFiniteLimit μ (P ⊗ₘ κ) X D hD Y hY reg mr S hS supp ref y A a π θ
      (stack_inBox π θ (box₁ _ (interior_subset in₁)) (fun t => box₂ _ (interior_subset (in₂ t)))) πhat fit Q w := by
  obtain ⟨fbox, con, center, roots, det⟩ :=
    finite_maximizer_equations μ P κ X mx ind law D hD Y hY reg mr S hS supp ref y A a hz π θ
      K₁ K₂ hk₁ box₁ in₁ hk₂ box₂ in₂ h₁ cells ident πhat fit admit opt₁ opt₂ h₂
  exact finite_common_fitted_fclts μ (P ⊗ₘ κ) X mx ind law D hD Y hY (stackDesign ref A) (fun _ => a)
    (stackStage r q ref) (fun i => Pi.single i 1) reg mr S hS supp (stackCut r q ref y) (stack π θ)
    (stack_inBox π θ (box₁ _ (interior_subset in₁)) (fun t => box₂ _ (interior_subset (in₂ t))))
    (fun p => stack (πhat p) (fit p)) fbox con center roots det Q w hw hi hN

end DRSelection.FiniteThreshold
