import CovariateCurveClass
import FiniteCovariateDelta

open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.JointScore DRSelection.JointBootstrap DRSelection.TwoStep DRSelection.Fit
open DRSelection.ScoreCovariates DRSelection.HadamardDelta DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k l : ℕ}

def CovariateCurve.mean (m : CovariateCurve Z) (P : Measure Z) [IsProbabilityMeasure P] : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t : Time => ∫ z, m.value t.val z ∂P)
    m.envelope (fun t => by
      simpa using norm_integral_le_of_norm_le_const (μ:=P) (f:=m.value t.val) (ae_of_all _ (m.bound t.val)))

/-- Ordinary and bootstrap delta methods for the actual fitted coefficient
paths together with finitely many entire covariate curves indexed by the
interval. Neither an empirical-process limit nor a multiplier equicontinuity
hypothesis is supplied. Each curve may contain infinitely many test functions. -/
theorem fitted_interval_curve_delta (s : Design μ P κ r q k) (e : Estimator s)
    (m : Fin l → CovariateCurve Z)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (mw : ∀ n i, Measurable (w n i))
    (wi : ∀ n, iIndepFun (w n) (Q n)) (wn : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : (Fin ((r+q)+l) → Path) → F) (mf : Measurable f)
    {D : Set (Fin ((r+q)+l) → Path)} {L : (Fin ((r+q)+l) → Path) →L[ℝ] F}
    (deriv : HasTangentialDeriv f D (range (vectorEmbed ((r+q)+l)))
      (Fin.append (chartPaths s.truth) (fun j => (m j).mean P)) L) :
    ∃ (G : Fin (r+q) → OracleCoordinate (r+q) (Z × W) (P ⊗ₘ κ))
      (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hn : ∀ u, (pathMatrix H u).det ≠ 0),
      (∀ i u, (G i).eval u = populationScores s i u) ∧ (∀ u, pathMatrix H u = populationJacobian s u) ∧
      let g := fun i => (curveStack G m Prod.fst measurable_fst i).2
      let x := Fin.append (chartPaths s.truth) (fun j => (m j).mean P)
      let t := fun n : ℕ => (Real.sqrt n)⁻¹
      let base := fun n o => Fin.append (estimatedChange s e n o)
        (secondBlock (a:=r+q) (b:=l) (fun i => (g i).empirical s.X n o))
      let B := fun n o v => Fin.append (multiplierChange s e (w n) o v)
        (secondBlock (a:=r+q) (b:=l) (multiplierPaths (P ⊗ₘ κ) g s.X n o (w n) v))
      Tendsto (fun n => (μ : Measure Ω) {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
      VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => (Q n).real
        {v | x+t n • base n o+t n • B n o v ∉ D}) →
      ∃ ν : ProbabilityMeasure (Fin ((r+q)+l) → C(Interval,ℝ)), Marginals (P ⊗ₘ κ) g ν ∧
        let target := (((ν : Measure _).map (vectorEmbed ((r+q)+l))).map
          (liftWithMoments (embeddedMatrixOp (-(inversePathField H hn))) l)).map L
        (∀ h : F →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o))))
          atTop (𝓝 (∫ z, h z ∂target)) ∧ Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o))))
          atTop (𝓝 (∫ z, h z ∂target))) ∧
        VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n)
          (fun v => change f (x+t n • base n o) (t n) (B n o v)) target) := by
  obtain ⟨G,H,hn,_,hG,hH,_,_,_,rep,repB⟩ := fitted_interval_experiment s e Q w mw wi wn
  refine ⟨G,H,hn,hG,hH,?_⟩
  intro g x t base B dom domB
  have ht : Tendsto t atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
      simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact tendsto_inv_atTop_zero.comp hs
  have pos : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hp
    exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp))
  have measB (n : ℕ) (o : Ω) : Measurable (B n o) :=
    measurable_cell_moment_draw s.X s.D s.Y s.scoreCells s.jacobianCells _ g o (w n) (mw n)
  have measY (n : ℕ) (o : Ω) :
      AEMeasurable (fun v => change f (x+t n • base n o) (t n) (B n o v)) (Q n) := by
    let a := x+t n • base n o
    have hc : Continuous (fun z : Fin ((r+q)+l) → Path => a+t n • z) := by fun_prop
    exact ((continuous_const_smul (t n)⁻¹).measurable.comp
      ((continuous_sub_right (f a)).measurable.comp (mf.comp (hc.measurable.comp (measB n o))))).aemeasurable
  apply fitted_coordinate_delta (d:=r+q) (q:=r+q) (k:=l) (μ : Measure Ω) (P ⊗ₘ κ) s.X
    s.measurableX s.iid s.law g Q w mw wi wn _ (estimatedChange s e)
    (fun n o => multiplierChange s e (w n) o) deriv ht pos
  · simpa only [g,curveStack_score_empirical] using rep
  · simpa only [g,curveStack_score_multiplier] using repB
  · exact fun n o => (measB n o).aemeasurable
  · exact measY
  · exact dom
  · exact domB

end DRSelection.IntervalDR
