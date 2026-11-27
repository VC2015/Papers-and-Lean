import DonskerFitted
import DonskerNetCanonical
import FiniteMomentFunctional

/-! The first-step coefficient is a Euclidean vector shared by all outcome
thresholds. Reading its redundant path coordinates at one threshold recovers
the parameter space used by the two functional delta-method corollaries. -/
open Set Filter MeasureTheory ProbabilityTheory DRSelection.JointBootstrap DRSelection.JointScore
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.TwoStep DRSelection.HadamardDelta DRSelection.Fit DRSelection.Model
open scoped Topology BoundedContinuousFunction Matrix
noncomputable section
namespace DRSelection.IntervalDR

abbrev PaperState (r q : ℕ) (I : Type*) [TopologicalSpace I] :=
  ((Fin r → ℝ) × (Fin q → Path)) × (I →ᵇ ℝ)

variable {r q : ℕ} {I : Type*} [TopologicalSpace I]

/-- Read the shared first-step vector once. The outcome curves and the
covariate process retain all their coordinates. -/
noncomputable def paperParameters (r q : ℕ) (I : Type*) [TopologicalSpace I] (t : Time) :
    ClassState (r+q) I →L[ℝ] PaperState r q I :=
  ((ContinuousLinearMap.pi fun i => (BoundedContinuousFunction.evalCLM ℝ t).comp
    (ContinuousLinearMap.proj (Fin.castAdd q i))).prod secondBlock).prodMap (ContinuousLinearMap.id ℝ _)

theorem paperParameters_apply (t : Time) (z : ClassState (r+q) I) :
    paperParameters r q I t z =
      ((fun i => z.1 (i.castAdd q) t, fun j => z.1 (Fin.natAdd r j)),z.2) := rfl

/-- Conversely, insert a Euclidean first-step vector as a vector of constant
paths in the stacked score coordinates. -/
noncomputable def restorePaperParameters (r q : ℕ) (I : Type*) [TopologicalSpace I] :
    PaperState r q I →L[ℝ] ClassState (r+q) I :=
  let constMap : ℝ →L[ℝ] Path := (ContinuousLinearMap.id ℝ ℝ).smulRight
    (BoundedContinuousFunction.const Time (1 : ℝ))
  let π : ((Fin r → ℝ) × (Fin q → Path)) →L[ℝ] (Fin r → Path) :=
    (ContinuousLinearMap.pi fun i => constMap.comp (ContinuousLinearMap.proj i)).comp
      (ContinuousLinearMap.fst ℝ _ _)
  (stackBlocks π (ContinuousLinearMap.snd ℝ _ _)).prodMap (ContinuousLinearMap.id ℝ _)

@[simp] theorem paperParameters_restore (t : Time) (x : PaperState r q I) :
    paperParameters r q I t (restorePaperParameters r q I x) = x := by
  rcases x with ⟨⟨a,b⟩,m⟩
  rw [paperParameters_apply]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_)) rfl
  · simp [restorePaperParameters,stackBlocks]
  · simp [restorePaperParameters,stackBlocks]

theorem paperParameters_chart (t : Time) (a : Vec r) (b : Interval → Vec q) (m : I →ᵇ ℝ) :
    paperParameters r q I t (chartPaths (fun u => Fin.append a (b u)),m) = ((a,chartPaths b),m) := by
  rw [paperParameters_apply]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (chartPaths_secondBlock (fun _ => a) b)) rfl
  change boundedVersion (fun u => Fin.append a (b u) (Fin.castAdd q i)) t = a i
  simp only [Fin.append_left]
  exact boundedVersion_agrees ⟨|a i|,fun _ => le_rfl⟩ t

theorem paperParameters_tangent (t : Time) (d : I → I → ℝ) :
    MapsTo (paperParameters r q I t) (range (vectorEmbed (r+q)) ×ˢ uniformIndexPaths d)
      (((univ : Set (Fin r → ℝ)) ×ˢ range (vectorEmbed q)) ×ˢ uniformIndexPaths d) := by
  rintro x ⟨⟨b,hb⟩,h⟩
  refine ⟨⟨mem_univ _,⟨fun j => b (Fin.natAdd r j),?_⟩⟩,h⟩
  change (fun j => vectorEmbed (r+q) b (Fin.natAdd r j)) = (fun j => x.1 (Fin.natAdd r j))
  rw [hb]

/-- A derivative on Euclidean selection directions, continuous outcome
directions, and uniformly continuous covariate directions suffices. -/
theorem paper_tangential_deriv (t : Time) (d : I → I → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PaperState r q I → F} {D : Set (PaperState r q I)} {x : ClassState (r+q) I}
    {L : PaperState r q I →L[ℝ] F}
    (deriv : HasTangentialDeriv f D (((univ : Set (Fin r → ℝ)) ×ˢ range (vectorEmbed q)) ×ˢ
      uniformIndexPaths d) (paperParameters r q I t x) L) :
    HasTangentialDeriv (f ∘ paperParameters r q I t) (paperParameters r q I t ⁻¹' D)
      (range (vectorEmbed (r+q)) ×ˢ uniformIndexPaths d) x (L.comp (paperParameters r q I t)) :=
  tangential_precomp_linear _ deriv (paperParameters_tangent t d)

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W}
  [IsMarkovKernel κ] {k : ℕ}

/-- The first step of the fitted statistic equals the scaled error in the
single selection coefficient vector, for every sample and choice of threshold. -/
theorem paperParameters_estimatedChange (s : Design μ P κ r q k) (e : Estimator s)
    (t : Time) (n : ℕ) (o : Ω) (h : I →ᵇ ℝ) :
    paperParameters r q I t (estimatedChange s e n o,h) =
      ((Real.sqrt n • (e.selection (n,o) - s.π),
        Real.sqrt n • (chartPaths (e.outcome (n,o)) - chartPaths s.θ)),h) := by
  let A := paperParameters r q I t
  have eq : (A (estimatedChange s e n o,h)).1 =
      (Real.sqrt n • ((A (chartPaths (e.fitted (n,o)),h)).1 -
        (A (chartPaths s.truth,h)).1)) := by
    rfl
  refine Prod.ext ?_ rfl
  change (A (estimatedChange s e n o,h)).1 = _
  rw [eq]
  change Real.sqrt n • ((paperParameters r q I t (_,h)).1 - (paperParameters r q I t (_,h)).1) = _
  rw [show e.fitted (n,o) = fun u => Fin.append (e.selection (n,o)) (e.outcome (n,o) u) from rfl,
    show s.truth = fun u => Fin.append s.π (s.θ u) from rfl,paperParameters_chart,paperParameters_chart]
  rfl

/-- On a nonsingular sample the first block of the stacked Newton update
is exactly the update from the selection equation alone. In particular its
value is the same at every threshold sharing the first equation and score. -/
theorem first_lowerChart_update (U : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin q) (Fin r) ℝ) (V : Matrix (Fin q) (Fin q) ℝ)
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) (z : Fin (r+q) → ℝ) (i : Fin r) :
    -((lowerChart U C V)⁻¹ *ᵥ z) (i.castAdd q) = -(U⁻¹ *ᵥ (fun j => z (j.castAdd q))) i := by
  rw [inv_lowerChart U C V hu hv]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_add,inverseBlock]

end DRSelection.IntervalDR
