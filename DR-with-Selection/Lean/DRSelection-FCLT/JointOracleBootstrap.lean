import CoordinateModulus
import JointOracleGrid
import OracleCoordinate
import JointCenteredTarget

/-! A common Gaussian weight on each observation produces a vector of
score paths. Joint finite-dimensional convergence identifies its cross-
covariances, while the finitely many coordinate moduli give tightness. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.OracleBootstrap DRSelection.VectorIntervalGrid
open DRSelection.FCLT.Chaining DRSelection.FCLT.Brackets DRSelection.JointScore
open scoped Topology BoundedContinuousFunction

noncomputable section
namespace DRSelection.JointBootstrap
variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O] {k : ℕ} {p : Fin k → ℕ}

/-- The score vector from a bootstrap draw. Each coordinate may have its
own nuisance dimension, coefficient functions, selected set and outcome. -/
noncomputable def oracleStack {P : Measure S} (G : (c : Fin k) → OracleCoordinate (p c) S P)
    (W : ℕ → O → S) {n : ℕ} (o : O) {V : Type*} (w : Fin n → V → ℝ) : V → Fin k → Path :=
  jointPathSum (fun c i => oracleRow (G c).θ (G c).a (G c).b (G c).D (G c).Y
    (G c).K (G c).bound (W i.val o)) w

/-- A compatible joint continuous law is the conditional process limit.
The finite-dimensional covariance and continuum error are both verified
for the score vector with the shared Gaussian multipliers. -/
theorem joint_oracle_bootstrap_to
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (ν : Measure (Fin k → C(Interval,ℝ))) [IsProbabilityMeasure ν]
    (hgrid : ∀ m, ∃ hV : Matrix.PosSemidef (popCov P (fun q =>
        (G (unpack k m q).1).eval (node m (unpack k m q).2).val)),
      ν.map (fun z q => z (unpack k m q).1 (node m (unpack k m q).2).val) = gridGaussianLaw hV.sqrt) :
    VanishesInOuterProbability (fun _ => μ) (fun n o =>
      lawGap (Q n) (oracleStack G W o (w n)) (ν.map (vectorEmbed k))) := by
  have ind : Pairwise (fun i j => IndepFun (W i) (W j) μ) := fun _ _ h => hiid.indepFun h
  have same (i : ℕ) : IdentDistrib (W i) (W 0) μ μ :=
    ⟨(mw i).aemeasurable,(mw 0).aemeasurable,(law i).trans (law 0).symm⟩
  have base : IdentDistrib (W 0) id μ P := ⟨(mw 0).aemeasurable,aemeasurable_id,by simp [law]⟩
  let F c := oracleRow (G c).θ (G c).a (G c).b (G c).D (G c).Y (G c).K (G c).bound
  let X n (o : O) := oracleStack G W o (w n)
  have hX n (o : O) (h : BLTest (Fin k → Path)) :
      AEStronglyMeasurable (fun v => h.test (X n o v)) (Q n) :=
    (h.lip.continuous.measurable.comp (measurable_jointPathSum _ (w n) (hw n))).aestronglyMeasurable
  letI : IsProbabilityMeasure (ν.map (vectorEmbed k)) :=
    isProbabilityMeasure_map (vectorEmbed_continuous k).measurable.aemeasurable
  apply conditional_law_from_finite_grids (fun _ => μ) Q (ν.map (vectorEmbed k)) X hX
    (fun m => k*(32^m+1)) (read k) (extend k) (read_lipschitz k) (extend_lipschitz k)
    (fun m => joint_finite_grid μ P W mw ind same base F (fun c t => (G c).measurable t.val)
      (fun c t => (G c).lp t.val) Q w hw hi hN m ν (hgrid m))
  intro δ hδ κ hκ η hη
  have small : 0 < κ/((k:ℝ)+1) := by positivity
  let E (n : ℕ) (o : O) (c : Fin k) (h : ℝ) : Set (V n) := {v |
    let f := observedScore W (G c).a (G c).b (G c).D (G c).Y n o
    ∃ t s, nearby h t s ∧ δ < |projection (f t) (w n) v - projection (f s) (w n) v|}
  have osc (c : Fin k) : ∃ h > (0:ℝ), Tendsto (fun n =>
      μ.real {o | κ/((k:ℝ)+1) < (Q n).real (E n o c h)}) atTop (𝓝 0) :=
    gaussian_score_outer_equicontinuity μ P W ind same base (p c) (G c).a (G c).b
      (G c).D (G c).Y (G c).hD (G c).hY (G c).L (G c).B (G c).M (G c).hL (G c).hB
      (G c).hM (G c).lip (G c).jump (G c).stripBound Q w hw hi hN hδ small
  choose r hr lim using osc
  have near : ∀ᶠ m : ℕ in atTop, ∀ c, ∀ t : Time,
      nearby (r c) (curveIndex (G c).θ (G c).box t)
        (curveIndex (G c).θ (G c).box (node m (cell m t))) :=
    Filter.eventually_all.2 (fun c => curve_grid_near _ _ (G c).curve.continuous (hr c))
  obtain ⟨m,htarget,hnear⟩ := (((VectorIntervalGrid.target_grid_tail k ν δ hδ).eventually_lt_const hκ).and near).exists
  let A n (o : O) : Set (V n) := {v | δ < dist (X n o v) (extend k m (read k m (X n o v)))}
  have sub (n : ℕ) (o : O) : A n o ⊆ ⋃ c, E n o c (r c) := by
    intro v hv
    obtain ⟨c,hc⟩ := grid_error_subset k m (X n o v) hδ.le hv
    obtain ⟨t,ht⟩ := (grid_error_exceeds_iff (node m) (cell m) (X n o v c) hδ.le).mp hc
    apply mem_iUnion.2 ⟨c,?_⟩
    exact ⟨curveIndex (G c).θ (G c).box t,curveIndex (G c).θ (G c).box (node m (cell m t)),hnear c t,by
      simpa only [X,oracleStack,jointPathSum,pathSum_projection] using ht⟩
  refine ⟨m,htarget.le,?_⟩
  filter_upwards [(finite_outer_tail μ Q k (fun n o c => E n o c (r c)) A sub hκ lim).eventually_lt_const hη] with n hn
  exact hn.le

/-- For finitely many oracle score curves, the conditional law of the
whole Gaussian multiplier process converges to a tight law on continuous
paths. Its covariance at arbitrary coordinates and thresholds is the
population covariance of their observation-level scores. -/
theorem joint_oracle_bootstrap_fclt
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (hiid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i) = P) (G : (c : Fin k) → OracleCoordinate (p c) S P)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    ∃ ν : ProbabilityMeasure (Fin k → C(Interval,ℝ)), IsTightMeasureSet {(ν : Measure (Fin k → C(Interval,ℝ)))} ∧
      (∀ (j : ℕ) (c : Fin j → Fin k) (t : Fin j → Interval),
        ∃ hV : Matrix.PosSemidef (popCov P (fun i => (G (c i)).eval (t i))),
          (ν : Measure (Fin k → C(Interval,ℝ))).map (fun z i => z (c i) (t i)) = gridGaussianLaw hV.sqrt) ∧
      VanishesInOuterProbability (fun _ => μ) (fun n o =>
        lawGap (Q n) (oracleStack G W o (w n)) ((ν : Measure (Fin k → C(Interval,ℝ))).map (vectorEmbed k))) := by
  obtain ⟨ν,htight,hg⟩ := joint_curve_target_cov P (fun c => (G c).eval) (fun c => (G c).measurable)
    (fun c => (G c).lp) _ (fun c => (G c).increment)
  exact ⟨ν,htight,hg,joint_oracle_bootstrap_to μ P W mw hiid law G Q w hw hi hN ν
    (fun m => hg _ (fun q => (unpack k m q).1) (fun q => (node m (unpack k m q).2).val))⟩

end DRSelection.JointBootstrap
