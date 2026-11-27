import FittedInfluence
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.Normed.Ring.Units

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal BigOperators
noncomputable section
namespace DRSelection.Inference.GridConsistency

variable {U E F S Ω : Type*} [PseudoMetricSpace U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {k : ℕ}

abbrev GridHessianFit (k : ℕ) (U E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Fin k → U) × (E →L[ℝ] E) × (Fin k → E →L[ℝ] F) × (Fin k → F →L[ℝ] F)

/-- At the fitted matrices, the two steps use the following inverse operators. -/
noncomputable def inverseHessians (p : GridHessianFit k U E F) : (E →L[ℝ] E) × (Fin k → F →L[ℝ] F) :=
  (Ring.inverse p.2.1, fun j => Ring.inverse (p.2.2.2 j))

/-- Invert both Hessians and apply the requested contrast at each grid point. -/
noncomputable def invertHessianFit (c : Fin k → F →L[ℝ] ℝ) (p : GridHessianFit k U E F) : GridFit k U E F :=
  (p.1, (inverseHessians p).1, p.2.2.1, fun j => (c j).comp ((inverseHessians p).2 j))

theorem continuousAt_inverseHessians (p : GridHessianFit k U E F)
    (h₁ : IsUnit p.2.1) (h₂ : ∀ j, IsUnit (p.2.2.2 j)) : ContinuousAt inverseHessians p := by
  have hi₁ : ContinuousAt Ring.inverse p.2.1 := by
    rw [← h₁.unit_spec]; exact NormedRing.inverse_continuousAt h₁.unit
  have hi₂ (j : Fin k) : ContinuousAt Ring.inverse (p.2.2.2 j) := by
    rw [← (h₂ j).unit_spec]; exact NormedRing.inverse_continuousAt (h₂ j).unit
  have pr₁ : Continuous (fun x : GridHessianFit k U E F => x.2.1) := continuous_fst.comp continuous_snd
  have pr₂ (j : Fin k) : Continuous (fun x : GridHessianFit k U E F => x.2.2.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  unfold inverseHessians
  apply ContinuousAt.prodMk (hi₁.comp (x := p) pr₁.continuousAt)
  apply continuousAt_pi.mpr
  intro j
  have hj := (hi₂ j).comp (x := p) (pr₂ j).continuousAt
  exact hj

theorem continuousAt_invertHessianFit (c : Fin k → F →L[ℝ] ℝ) (p : GridHessianFit k U E F)
    (h₁ : IsUnit p.2.1) (h₂ : ∀ j, IsUnit (p.2.2.2 j)) :
    ContinuousAt (invertHessianFit c) p := by
  have hinv := continuousAt_inverseHessians p h₁ h₂
  have prC : Continuous (fun x : GridHessianFit k U E F => x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  unfold invertHessianFit
  apply ContinuousAt.prodMk continuous_fst.continuousAt
  apply ContinuousAt.prodMk hinv.fst
  apply ContinuousAt.prodMk prC.continuousAt
  apply continuousAt_pi.mpr
  intro j
  have hc : Continuous (fun x : F →L[ℝ] F => (c j).comp x) :=
    (ContinuousLinearMap.compL ℝ F F ℝ (c j)).continuous
  exact hc.continuousAt.comp (continuousAt_pi.mp hinv.snd j)

variable [MeasurableSpace Ω]

private theorem map_at_const_in_measure {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (μ : Measure Ω) (p : A) (g : A → B) (hg : ContinuousAt g p)
    (fit : ℕ → Ω → A) (hin : TendstoInMeasure μ fit atTop (fun _ => p)) :
    TendstoInMeasure μ (fun n ω => g (fit n ω)) atTop (fun _ => g p) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hin δ hδ) (fun _ => zero_le _)
    (fun n => measure_mono ?_)
  intro ω h
  by_contra hfar
  exact (not_lt_of_ge h) (hd (lt_of_not_ge hfar))

/-- All the fitted inverse Hessians converge jointly in operator norm, including
the full second-step inverse at each finite-grid index. -/
theorem inverseHessians_consistent (μ : Measure Ω) (p : GridHessianFit k U E F)
    (h₁ : IsUnit p.2.1) (h₂ : ∀ j, IsUnit (p.2.2.2 j))
    (fit : ℕ → Ω → GridHessianFit k U E F) (hin : TendstoInMeasure μ fit atTop (fun _ => p)) :
    TendstoInMeasure μ (fun n ω => inverseHessians (fit n ω)) atTop (fun _ => inverseHessians p) :=
  map_at_const_in_measure μ p inverseHessians (continuousAt_inverseHessians p h₁ h₂) fit hin

/-- Joint consistency of the nuisance, both Hessians, and the cross Jacobian
implies joint consistency of the inverse operators used in the influence
function. The implication uses only the outer measures of deviation events. -/
theorem invertHessianFit_consistent (μ : Measure Ω) (c : Fin k → F →L[ℝ] ℝ)
    (p : GridHessianFit k U E F) (h₁ : IsUnit p.2.1) (h₂ : ∀ j, IsUnit (p.2.2.2 j))
    (fit : ℕ → Ω → GridHessianFit k U E F) (hin : TendstoInMeasure μ fit atTop (fun _ => p)) :
    TendstoInMeasure μ (fun n ω => invertHessianFit c (fit n ω)) atTop (fun _ => invertHessianFit c p) :=
  map_at_const_in_measure μ p (invertHessianFit c) (continuousAt_invertHessianFit c p h₁ h₂) fit hin

/-- The probability that any fitted Hessian on this finite grid is singular
vanishes. Thus arbitrary definitions on singular samples have asymptotically
negligible probability. -/
theorem singularHessianFit_vanishes (μ : Measure Ω) (p : GridHessianFit k U E F)
    (h₁ : IsUnit p.2.1) (h₂ : ∀ j, IsUnit (p.2.2.2 j))
    (fit : ℕ → Ω → GridHessianFit k U E F) (hin : TendstoInMeasure μ fit atTop (fun _ => p)) :
    Tendsto (fun n => μ {ω | ¬ (IsUnit (fit n ω).2.1 ∧ ∀ j, IsUnit ((fit n ω).2.2.2 j))})
      atTop (𝓝 0) := by
  let good : Set (GridHessianFit k U E F) := {q | IsUnit q.2.1 ∧ ∀ j, IsUnit (q.2.2.2 j)}
  have hopen : IsOpen good := by
    have q₁ : Continuous (fun x : GridHessianFit k U E F => x.2.1) :=
      continuous_fst.comp continuous_snd
    have q₂ (j : Fin k) : Continuous (fun x : GridHessianFit k U E F => x.2.2.2 j) :=
      (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hboth := (Units.isOpen.preimage q₁).inter
      (isOpen_iInter_of_finite fun j => Units.isOpen.preimage (q₂ j))
    convert hboth using 1
    ext x
    simp [good]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen p ⟨h₁,h₂⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hin δ hδ) (fun _ => zero_le _)
    (fun n => measure_mono ?_)
  intro ω h
  by_contra hfar
  exact h (hball (Metric.mem_ball.mpr (lt_of_not_ge hfar)))

open DRSelection.Bootstrap

/-- With nonsingular population Hessians, the finite-grid conditional
bootstrap limit follows from consistency of the estimated Hessians themselves. -/
theorem iid_hessian_plugin_multiplier_limit [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → Ω → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (s₁ : Fin k → U → S → E) (s₂ : Fin k → U → S → F)
    (c : Fin k → F →L[ℝ] ℝ) (p : GridHessianFit k U E F)
    (h₁ : IsUnit p.2.1) (h₂ : ∀ j, IsUnit (p.2.2.2 j))
    (bounds : GridScoreBounds s₁ s₂ (invertHessianFit c p))
    (fit : ℕ → Ω → GridHessianFit k U E F) (hin : TendstoInMeasure μ fit atTop (fun _ => p))
    (mψ : ∀ j, Measurable (fittedInfluence s₁ s₂ (invertHessianFit c p) j))
    (mf : ∀ n j (i : Fin n), Measurable (fun ω =>
      fittedInfluence s₁ s₂ (invertHessianFit c (fit n ω)) j (W i.val ω)))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ hV : Matrix.PosSemidef (popCov P (fittedInfluence s₁ s₂ (invertHessianFit c p))),
      VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
        (fun v j => Real.sqrt n * increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v)
          (fun i => fittedInfluence s₁ s₂ (invertHessianFit c (fit n d)) j (W i.val d)))
        (gridGaussianLaw hV.sqrt)) :=
  iid_two_step_plugin_multiplier_limit μ P W ind same law s₁ s₂ _ bounds _
    (invertHessianFit_consistent μ c p h₁ h₂ fit hin) mψ mf Q w hw hi hN

end DRSelection.Inference.GridConsistency
