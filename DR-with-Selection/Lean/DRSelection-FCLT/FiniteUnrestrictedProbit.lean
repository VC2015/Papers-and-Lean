import ProbitUniqueness
import FiniteMaximizerLaw

/-! At a fixed observed cutoff the inclusive binary category can be used
as a constant threshold process. This preserves the first-stage probit
likelihood and its derivatives exactly, even at outcome atoms. -/
open Filter MeasureTheory ProbabilityTheory Set Classical
open DRSelection.Fit DRSelection.Model DRSelection.StochasticZ DRSelection.IntervalDR DRSelection.GaussianDyadic
open scoped Topology ProbabilityTheory
noncomputable section
namespace DRSelection.FiniteThreshold
variable {r q n k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

/-- The compact first-stage fit in the finite-cutoff theorem is eventually
the unique unrestricted global probit maximizer, in outer probability. -/
theorem finite_unrestricted_first_stage_unique (μ : ProbabilityMeasure O) (P : Measure Z) [IsProbabilityMeasure P]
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
: ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure), ∀ x,
      IsMaxOn (cutoffEmpirical (selectionDesign r q A) a .selection [] reg D Y X p (y ref)) univ x ↔ x=πhat p := by
  let Y' := codeCutoff Y (y ref)
  have pop {b : ℕ} (A' : Fin 3 → Fin k → Fin b → ℝ) (st : Stage) (dirs : List (Vec b)) (t : Interval) (x : Vec b) :
      populationEntry (P ⊗ₘ κ) A' a st dirs reg D Y' t x = cutoffPopulation (P ⊗ₘ κ) A' a st dirs reg D Y (y ref) x := by
    unfold populationEntry cutoffPopulation
    rw [row_codeCutoff]
  have emp {b : ℕ} (A' : Fin 3 → Fin k → Fin b → ℝ) (st : Stage) (dirs : List (Vec b)) (p : ℕ × O) (t : Interval) (x : Vec b) :
      empiricalEntry A' a st dirs reg D Y' X p t x = cutoffEmpirical A' a st dirs reg D Y X p (y ref) x := by
    unfold empiricalEntry cutoffEmpirical
    rw [row_codeCutoff]
  have noMass {l u : ℝ} (hl : 0≤l) (hlu : l≤u) (hu : u≤1) : ScoreIncrements.band D Y' l u = ∅ := by
    apply eq_empty_of_subset_empty
    rintro z ⟨_,h₁,h₂⟩
    simp only [min_eq_left hlu,max_eq_right hlu,Y',codeCutoff] at h₁ h₂
    split_ifs at h₁ h₂ <;> linarith
  let s : Design μ P κ r q k := {
    X := X, measurableX := mx, iid := ind, law := law, D := D, measurableD := hD, Y := Y',
    measurableY := measurable_codeCutoff hY _, M := 0, nonnegM := le_rfl, density := fun _ _ => 0,
    selectedMass := fun _ _ hl hlu hu => .of_forall fun z => by simp [noMass hl hlu hu],
    densityBound := fun _ _ _ _ _ => .of_forall fun z => by simp,
    reg := reg, measurableReg := mr, support := S, compactSupport := hS, inSupport := supp,
    A := A, a := a, selectionOnly := hz, π := π, θ := fun _ => θ ref, K₁ := K₁, K₂ := K₂,
    compact₁ := hk₁, box₁ := box₁, interior₁ := in₁, compact₂ := hk₂, box₂ := box₂, interior₂ := fun _ => in₂ ref,
    correctCells := fun t => by
      have eq : Y' ⁻¹' Iic (t:ℝ) = Y ⁻¹' Iic (y ref) := Set.ext fun z => codeCutoff_le Y _ t z
      simpa only [CorrectCells,eq] using cells ref,
    identification := fun t x hx eq => ident ref x hx (fun i => by simpa only [pop] using eq i),
    firstHessian := by simpa only [pop] using h₁,
    secondHessian := fun t => by simpa only [pop,cutoffH₂] using h₂ ref }
  let condition (p : ℕ × O) := πhat p ∈ K₁ ∧ fit p ref ∈ K₂
  have good : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => (μ : Measure O).toOuterMeasure), condition p :=
    admit.mono (fun p h => ⟨h.1,h.2 ref⟩)
  let b₁ p := if condition p then πhat p else π
  let b₂ p := if condition p then fit p ref else θ ref
  let e : Estimator s := {
    selection := b₁, outcome := fun p _ => b₂ p,
    admissible := fun p => by
      by_cases hp : condition p
      · exact ⟨by simpa [b₁,hp,s] using hp.1,fun _ => by simpa [b₂,hp,s] using hp.2⟩
      · exact ⟨by simpa [s,b₁,hp] using interior_subset in₁,fun _ => by simpa [s,b₂,hp] using interior_subset (in₂ ref)⟩,
    maximizesSelection := by
      filter_upwards [good,opt₁] with p hp h x hx
      simpa only [s,b₁,if_pos hp,emp] using h hx,
    maximizesOutcome := by
      filter_upwards [good,opt₂] with p hp h t x hx
      simpa only [s,b₁,b₂,if_pos hp,emp] using h ref hx }
  filter_upwards [Selection.unrestricted_first_stage_unique s e,good] with p h hp x
  have eq : empiricalEntry (selectionDesign r q A) a .selection [] reg D Y' X p ⟨0,by norm_num⟩ =
      cutoffEmpirical (selectionDesign r q A) a .selection [] reg D Y X p (y ref) := funext (emp _ _ _ p _)
  simpa only [s,e,b₁,if_pos hp,eq] using h x

end DRSelection.FiniteThreshold
