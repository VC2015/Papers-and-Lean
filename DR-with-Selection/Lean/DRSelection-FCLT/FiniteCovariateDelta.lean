import CovariateLift
import VectorPathConditionalDelta

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.IntervalPaths DRSelection.VectorIntervalGrid
open DRSelection.JointScore DRSelection.TwoStep DRSelection.Bootstrap DRSelection.HadamardDelta
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ScoreCovariates
set_option maxHeartbeats 4000000

/-- The coefficient block and the appended empirical coordinates have a common
Gaussian limit before the delta method. Only the coefficient block needs
a fitted linearization. The appended coordinates may vary over the entire
interval. -/
theorem fitted_coordinate_delta
    {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {d q k : ℕ} {e : Fin (d+k) → ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (g : (i : Fin (d+k)) → Coordinate (e i) S P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    (H : Fin q → Fin d → C(Interval,ℝ))
    (fit : ℕ → O → Fin q → Path) (fitB : ∀ n, O → V n → Fin q → Path)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {f : (Fin (q+k) → Path) → F} {D : Set (Fin (q+k) → Path)} {x : Fin (q+k) → Path}
    {L : (Fin (q+k) → Path) →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D (range (vectorEmbed (q+k))) x L)
    (ht : Tendsto t atTop (𝓝 0)) (pos : ∀ᶠ n in atTop, 0<t n) :
    let raw := fun n o i => (g i).empirical W n o
    let rawB := fun n o => multiplierPaths P g W n o (w n)
    let base := fun n o => Fin.append (fit n o) (secondBlock (a:=d) (b:=k) (raw n o))
    let B := fun n o v => Fin.append (fitB n o v) (secondBlock (a:=d) (b:=k) (rawB n o v))
    (∀ δ > 0, Tendsto (fun n => μ {o | δ ≤ dist (embeddedMatrixOp H (firstBlock (raw n o))) (fit n o)})
      atTop (𝓝 0)) →
    (∀ δ > 0, VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real
      {v | δ < dist (fitB n o v) (embeddedMatrixOp H (firstBlock (rawB n o v))) })) →
    (∀ n o, AEMeasurable (B n o) (Q n)) →
    (∀ n o, AEMeasurable (fun v => change f (x+t n • base n o) (t n) (B n o v)) (Q n)) →
    Tendsto (fun n => μ {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
    VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real {v | x+t n • base n o+t n • B n o v ∉ D}) →
    ∃ ν : ProbabilityMeasure (Fin (d+k) → C(Interval,ℝ)), Marginals P g ν ∧
      let rawLaw := (ν : Measure (Fin (d+k) → C(Interval,ℝ))).map (vectorEmbed (d+k))
      let target := (rawLaw.map (liftWithMoments (embeddedMatrixOp H) k)).map L
      (∀ h : F →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o)))) atTop (𝓝 (∫ y, h y ∂target)) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o)))) atTop (𝓝 (∫ y, h y ∂target))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
        (fun v => change f (x+t n • base n o) (t n) (B n o v)) target) := by
  intro raw rawB base B rep repB mB mY dom domB
  obtain ⟨ν,_,marg,hj,boot⟩ := common_fclt μ P W mw iid law g Q w hw hi hN
  let A : (Fin (d+k) → Path) →L[ℝ] (Fin (q+k) → Path) := liftWithMoments (embeddedMatrixOp H) k
  let C₀ : (Fin (d+k) → C(Interval,ℝ)) →L[ℝ] (Fin (q+k) → C(Interval,ℝ)) := liftWithMoments (matrixPathMap H) k
  let rawν := ν.map (vectorEmbed_continuous (d+k)).measurable.aemeasurable
  let νfit := ν.map C₀.continuous.measurable.aemeasurable
  let target := νfit.map (vectorEmbed_continuous (q+k)).measurable.aemeasurable
  have eq : (rawν : Measure (Fin (d+k) → Path)).map A = (target : Measure (Fin (q+k) → Path)) := by
    change ((ν : Measure _).map (vectorEmbed (d+k))).map A = ((ν : Measure _).map C₀).map (vectorEmbed (q+k))
    rw [Measure.map_map A.continuous.measurable (vectorEmbed_continuous _).measurable,
      Measure.map_map (vectorEmbed_continuous _).measurable C₀.continuous.measurable]
    exact congrArg (Measure.map · (ν : Measure (Fin (d+k) → C(Interval,ℝ)))) (funext (liftWithMoments_embed (k:=k) H))
  have old : ∀ h : (Fin (q+k) → Path) →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (A (raw n o))))
      atTop (𝓝 (∫ z, h z ∂(target : Measure _))) := by
    intro h
    rw [← eq,integral_map A.continuous.measurable.aemeasurable h.continuous.aestronglyMeasurable]
    exact (hj (h.compContinuous ⟨A,A.continuous⟩)).1
  have close (δ : ℝ) (hδ : 0<δ) : Tendsto (fun n => μ {o | δ ≤ dist (A (raw n o)) (base n o)}) atTop (𝓝 0) := by
    simpa only [A,base,liftWithMoments_apply,append_same_dist] using rep δ hδ
  have closeB (δ : ℝ) (hδ : 0<δ) : VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real
      {v | δ < dist (B n o v) (A (rawB n o v))}) := by
    simpa only [A,B,liftWithMoments_apply,append_same_dist] using repB δ hδ
  have jointHJ (h : (Fin (q+k) → Path) →ᵇ ℝ) := (OuterWeak.hj_converging_together (fun _ => (⟨μ,inferInstance⟩ : ProbabilityMeasure O))
    (fun n o => A (raw n o)) base target old close h).1
  have mRaw (n : ℕ) (o : O) : AEMeasurable (rawB n o) (Q n) :=
    (JointBootstrap.measurable_jointPathSum _ (w n) (hw n)).aemeasurable
  have jointB := conditional_delta_transfer (A:=fun _ => O) (W:=V) (E:=Fin (d+k) → Path) (F:=Fin (q+k) → Path)
    (fun _ => μ) Q (rawν : Measure (Fin (d+k) → Path)) A rawB B mRaw mB boot closeB
  rw [eq] at jointB
  have tight : IsTightMeasureSet {(νfit : Measure (Fin (q+k) → C(Interval,ℝ)))} := isTightMeasureSet_singleton
  have conclusion := vector_path_hj_bootstrap_delta (d:=q+k) (A:=fun _ => O) (W:=V) (fun _ => μ) Q base B νfit tight
    deriv ht pos mB mY dom domB jointHJ jointB
  refine ⟨ν,marg,?_⟩
  dsimp only
  rw [show ((ν : Measure (Fin (d+k) → C(Interval,ℝ))).map (vectorEmbed (d+k))).map
    (liftWithMoments (embeddedMatrixOp H) k) = (target : Measure (Fin (q+k) → Path)) from eq]
  exact conclusion

/-- A fitted coefficient process and empirical covariate moments enter the
same smooth functional. Both experiments retain the observed cross-covariances.
Only the fitted coefficient block requires a linear representation. The
multiplier uses the same weight on all entries of an observation. -/
theorem fitted_finite_covariate_delta
    {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {d q k : ℕ} {e : Fin (d+k) → ℕ}
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    (scores : (i : Fin d) → OracleCoordinate (e (i.castAdd k)) S P)
    (m : Fin k → S → ℝ) (hm : ∀ j, Measurable (m j)) (lp : ∀ j, MemLp (m j) 2 P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i)=gaussianReal 0 1)
    (H : Fin q → Fin d → C(Interval,ℝ))
    (fit : ℕ → O → Fin q → Path) (fitB : ∀ n, O → V n → Fin q → Path)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {f : (Fin (q+k) → Path) → F} {D : Set (Fin (q+k) → Path)} {x : Fin (q+k) → Path}
    {L : (Fin (q+k) → Path) →L[ℝ] F} {t : ℕ → ℝ}
    (deriv : HasTangentialDeriv f D (range (vectorEmbed (q+k))) x L)
    (ht : Tendsto t atTop (𝓝 0)) (pos : ∀ᶠ n in atTop, 0<t n) :
    let g := withMoments (e:=e) scores m hm lp
    let raw := fun n o i => (g i).empirical W n o
    let rawB := fun n o => multiplierPaths P g W n o (w n)
    let base := fun n o => Fin.append (fit n o) (secondBlock (a:=d) (b:=k) (raw n o))
    let B := fun n o v => Fin.append (fitB n o v) (secondBlock (a:=d) (b:=k) (rawB n o v))
    (∀ δ > 0, Tendsto (fun n => μ {o | δ ≤ dist (embeddedMatrixOp H (firstBlock (raw n o))) (fit n o)})
      atTop (𝓝 0)) →
    (∀ δ > 0, VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real
      {v | δ < dist (fitB n o v) (embeddedMatrixOp H (firstBlock (rawB n o v))) })) →
    (∀ n o, AEMeasurable (B n o) (Q n)) →
    (∀ n o, AEMeasurable (fun v => change f (x+t n • base n o) (t n) (B n o v)) (Q n)) →
    Tendsto (fun n => μ {o | x+t n • base n o ∉ D}) atTop (𝓝 0) →
    VanishesInOuterProbability (fun _ => μ) (fun n o => (Q n).real {v | x+t n • base n o+t n • B n o v ∉ D}) →
    ∃ ν : ProbabilityMeasure (Fin (d+k) → C(Interval,ℝ)), Marginals P g ν ∧
      let rawLaw := (ν : Measure (Fin (d+k) → C(Interval,ℝ))).map (vectorEmbed (d+k))
      let target := (rawLaw.map (liftWithMoments (embeddedMatrixOp H) k)).map L
      (∀ h : F →ᵇ ℝ,
        Tendsto (fun n => OuterWeak.upper μ (fun o => h (change f x (t n) (base n o)))) atTop (𝓝 (∫ y, h y ∂target)) ∧
        Tendsto (fun n => OuterWeak.lower μ (fun o => h (change f x (t n) (base n o)))) atTop (𝓝 (∫ y, h y ∂target))) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o => lawGap (Q n)
        (fun v => change f (x+t n • base n o) (t n) (B n o v)) target) :=
  fitted_coordinate_delta μ P W mw iid law (withMoments (e:=e) scores m hm lp) Q w hw hi hN
    H fit fitB deriv ht pos

end DRSelection.ScoreCovariates
