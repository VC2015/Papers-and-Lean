import IntervalInference
import Mathlib.Topology.UnitInterval

open MeasureTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.JointBootstrap
open DRSelection.OuterWeak DRSelection.Bootstrap DRSelection.HadamardDelta
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

/-- Bounded sample paths are indexed by the physical thresholds. As on the
unit interval, the discrete topology on their domain permits jumps. -/
structure Cutoff (a b : ℝ) where
  value : Icc a b

noncomputable instance (a b : ℝ) : TopologicalSpace (Cutoff a b) := ⊥
noncomputable instance (a b : ℝ) : DiscreteTopology (Cutoff a b) := ⟨rfl⟩

noncomputable instance (priority := 1100) physicalVectorMeasurable (d : ℕ) (a b : ℝ) : MeasurableSpace (Fin d → (Cutoff a b →ᵇ ℝ)) := borel _
noncomputable instance physicalVectorBorel (d : ℕ) (a b : ℝ) : BorelSpace (Fin d → (Cutoff a b →ᵇ ℝ)) := ⟨rfl⟩

noncomputable def normalizedThreshold {a b : ℝ} (h : a < b) : C(Cutoff a b,Time) :=
  ⟨fun t => ⟨iccHomeoI a b h t.value⟩,continuous_of_discreteTopology⟩

@[simp] theorem normalizedThreshold_value {a b : ℝ} (h : a < b) (y : Cutoff a b) :
    ((normalizedThreshold h y).val : ℝ) = ((y.value:ℝ)-a)/(b-a) := rfl

private noncomputable def reindex {a b : ℝ} (h : a < b) : Path →L[ℝ] (Cutoff a b →ᵇ ℝ) :=
  LinearMap.mkContinuous {
    toFun := fun z => z.compContinuous (normalizedThreshold h)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } 1 (fun z => by simpa using z.norm_compContinuous_le (normalizedThreshold h))

/-- A coefficient change is multiplied by its physical scale. The
threshold chart is the same in the statistic and its bootstrap draw. -/
noncomputable def restoreUnits {d : ℕ} {a b : ℝ} (h : a < b) (scale : Fin d → ℝ) :
    (Fin d → Path) →L[ℝ] (Fin d → (Cutoff a b →ᵇ ℝ)) :=
  ContinuousLinearMap.pi fun i => scale i • ((reindex h).comp (ContinuousLinearMap.proj i))

noncomputable def physicalLevel {d : ℕ} {a b : ℝ} (h : a < b) (offset scale : Fin d → ℝ) (z : Fin d → Path)
    (i : Fin d) : Cutoff a b →ᵇ ℝ :=
  BoundedContinuousFunction.const _ (offset i) + restoreUnits h scale z i

theorem physicalLevel_apply {d : ℕ} {a b : ℝ} (h : a < b) (offset scale : Fin d → ℝ)
    (z : Fin d → Path) (i : Fin d) (y : Cutoff a b) :
    physicalLevel h offset scale z i y = offset i + scale i*z i (normalizedThreshold h y) := rfl

theorem restore_scaled_change {d : ℕ} {a b : ℝ} (h : a < b) (offset scale : Fin d → ℝ)
    (c : ℝ) (z x : Fin d → Path) :
    c • (physicalLevel h offset scale z - physicalLevel h offset scale x) =
      restoreUnits h scale (c • (z-x)) := by
  rw [map_smul,map_sub]
  congr 1
  funext i
  exact add_sub_add_left_eq_sub _ _ _

/-- A change of units maps the ordinary and conditional limits by the
same continuous linear transformation. -/
theorem common_law_linear_image {Ω F : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (T : ℕ → Ω → Fin d → Path) (B : ∀ n, Ω → V n → Fin d → Path) (ν : Measure (Fin d → Path))
    [IsProbabilityMeasure ν] (law : CommonEquationLaw μ Q T B ν) (L : (Fin d → Path) →L[ℝ] F) :
    (∀ g : F →ᵇ ℝ,
      Tendsto (fun n => upper μ (fun o => g (L (T n o)))) atTop (𝓝 (∫ x, g x ∂ν.map L)) ∧
      Tendsto (fun n => lower μ (fun o => g (L (T n o)))) atTop (𝓝 (∫ x, g x ∂ν.map L))) ∧
    VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n) (fun v => L (B n o v)) (ν.map L)) := by
  constructor
  · intro g
    rw [integral_map L.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact law.ordinary (g.compContinuous ⟨L,L.continuous⟩)
  · intro ε hε
    have pos : (0:ℝ) < 1+‖L‖ := by positivity
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (law.multiplier (ε/(1+‖L‖)) (div_pos hε pos))
    intro n
    apply measureReal_mono
    intro o h
    apply (div_lt_iff₀ pos).2
    simpa only [mul_comm] using lt_of_lt_of_le h (lawGap_linear (Q n) (B n o) ν L)
    exact measure_ne_top _ _

/-- Returning both the estimated levels and the draws to the original
interval and coefficient units preserves their common limiting law. -/
theorem fitted_limits_in_units {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
    {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : ProbabilityTheory.Kernel Z W}
    [ProbabilityTheory.IsMarkovKernel κ] {r q k : ℕ} (s : Design μ P κ r q k) (e : Estimator s)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, ProbabilityTheory.iIndepFun (w n) (Q n))
    (wn : ∀ n i, (Q n).map (w n i) = ProbabilityTheory.gaussianReal 0 1)
    {a b : ℝ} (ab : a < b) (offset scale : Fin (r+q) → ℝ) :
    let fit := fun (n : ℕ) o => DRSelection.Fit.chartPaths (e.fitted (n,o))
    let truth := DRSelection.Fit.chartPaths s.truth
    let T := fun (n : ℕ) o => Real.sqrt n • (physicalLevel ab offset scale (fit n o)-physicalLevel ab offset scale truth)
    ∃ Γ : ProbabilityMeasure (Fin (r+q) → C(Interval,ℝ)),
      let γ := ((Γ : Measure _).map (DRSelection.VectorIntervalGrid.vectorEmbed (r+q))).map (restoreUnits ab scale)
      (∀ g : (Fin (r+q) → (Cutoff a b →ᵇ ℝ)) →ᵇ ℝ,
        Tendsto (fun n => upper μ (fun o => g (T n o))) atTop (𝓝 (∫ z, g z ∂γ)) ∧
        Tendsto (fun n => lower μ (fun o => g (T n o))) atTop (𝓝 (∫ z, g z ∂γ))) ∧
        VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o =>
          lawGap (Q n) (fun v => restoreUnits ab scale (multiplierChange s e (w n) o v)) γ) := by
  obtain ⟨_,_,Γ,_,_,_,law⟩ := fitted_interval_limits s e Q w mw wi wn
  refine ⟨Γ,?_⟩
  let γ := (Γ : Measure _).map (DRSelection.VectorIntervalGrid.vectorEmbed (r+q))
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_map
    (DRSelection.VectorIntervalGrid.vectorEmbed_continuous _).measurable.aemeasurable
  simpa only [restore_scaled_change] using common_law_linear_image (μ : Measure Ω) Q _ _ γ law (restoreUnits ab scale)

end DRSelection.IntervalDR
