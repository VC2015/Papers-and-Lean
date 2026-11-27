import OracleEmpiricalPath
import ScoreCurveGridLaw

/-! The ordinary empirical score along a fixed parameter curve converges to
its continuous Gaussian limit in the supremum norm. The sample score may
jump at selected outcomes, so convergence is stated in terms of upper and
lower expectations of every bounded continuous functional. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths
open DRSelection.FCLT.Chaining DRSelection.FCLT.Brackets DRSelection.ScoreLimit
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.Empirical
variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]

/-- Matching the centered score covariance at the finite grids identifies
the limiting distribution. Simultaneous control of all nearby parameter
and threshold pairs allows us to pass from the grids to the entire curve. -/
theorem oracle_curve_hj (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mW : ∀ i, Measurable (W i)) (ind : iIndepFun W μ) (law : ∀ i, μ.map (W i)=P)
    {d : ℕ} (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) (hθ : Continuous θ)
    (a b : (Fin d → ℝ) → S → ℝ) (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (meas : ∀ x, Measurable (a x) ∧ Measurable (b x))
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M) (lip : ScoreLipschitz a b L)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ s ∈ D, |b x s| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (K : ℝ) (bound : ∀ t w, |marked (a (θ t)) (b (θ t)) D Y t.val w| ≤ K)
    (ν : ProbabilityMeasure C(Interval,ℝ)) :
    let G := fun (t : Interval) => marked (a (θ t)) (b (θ t)) D Y t.val
    let mg : ∀ t, Measurable (G t) := fun _ => (meas _).1.add
      ((meas _).2.ite (hD.inter (measurableSet_le hY measurable_const)) measurable_const)
    let h2 : ∀ t, MemLp (G t) 2 P := fun t => MemLp.of_bound (mg t).aestronglyMeasurable K (ae_of_all _ (bound t))
    (∀ m, (ν : Measure C(Interval,ℝ)).map (fun z j => z (node m j).val) =
      (centeredGridLaw P G mg h2 (fun j => (node m j).val) : Measure _)) →
    ∀ test : Path →ᵇ ℝ,
      Tendsto (fun n => DRSelection.OuterWeak.upper μ (fun o => test (oracleEmpiricalPath P G K bound W n o)))
        atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) ∧
      Tendsto (fun n => DRSelection.OuterWeak.lower μ (fun o => test (oracleEmpiricalPath P G K bound W n o)))
        atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) := by
  intro G mg h2 matchGrid test
  let F := oracleEmpiricalPath P G K bound W
  let pts := fun m (j : Fin (32^m+1)) => (node m j).val
  let νpath := ν.map measurable_embed.aemeasurable
  have hm (m : ℕ) : Measurable (readGrid (node m)) := (readGrid_lipschitz _).continuous.measurable
  have hSample (m n : ℕ) : Measurable (readGrid (node m) ∘ F n) :=
    DRSelection.CLT.measurable_scaledGridSum (fun i => centeredRow P G (pts m) ∘ W i)
      (fun i => (measurable_centeredRow P G mg (pts m)).comp (mW i)) n
  apply DRSelection.OuterWeak.hj_from_finite_grids
    (fun _ => ⟨μ,inferInstance⟩) F νpath (fun m => 32^m+1)
    (fun m => readGrid (node m)) (fun m => extendGrid (cell m)) hm
    (fun m => (extendGrid_lipschitz _).continuous) hSample _ _ _ test
  · intro m
    have eq : νpath.map (hm m).aemeasurable = centeredGridLaw P G mg h2 (pts m) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map (hm m) measurable_embed).trans (matchGrid m)
    rw [eq]
    exact centered_grid_clt μ P W mW ind law G mg h2 (pts m)
  · have hr := (continuous_embed.measurableEmbedding isometry_embed.injective).measurableSet_range
    filter_upwards [ae_map_mem_range embed hr (ν : Measure C(Interval,ℝ))] with z hz
    obtain ⟨g,rfl⟩ := hz
    exact target_grid_tendsto g
  · intro δ η hδ hη
    exact oracleCurve_grid_approx μ P W mW ind law θ box hθ a b D Y hD hY meas L B M hL hB hM
      lip jump stripBound K bound hδ hη

end DRSelection.Empirical
