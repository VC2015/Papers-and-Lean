import OracleCurveGrid
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.FCLT.Chaining DRSelection.FCLT.Brackets
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.OracleBootstrap

variable {d : ℕ} {S : Type*}

noncomputable def curveIndex (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) (t : Time) : ScoreIndex d :=
  (⟨θ t.val,box t.val⟩,t.val.val)

/-- Uniform continuity of the true parameter curve puts each observation
threshold and its left grid anchor in the same deterministic neighborhood
of the parameter–threshold index set. -/
theorem curve_grid_near (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1)
    (hθ : Continuous θ) {h : ℝ} (hh : 0 < h) : ∀ᶠ m : ℕ in atTop, ∀ t : Time,
      nearby h (curveIndex θ box t) (curveIndex θ box (node m (cell m t))) := by
  obtain ⟨ε,hε,hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hθ) h hh
  have rate : Tendsto (fun m : ℕ => 1/(32:ℝ)^m) atTop (𝓝 0) := by
    simpa only [one_div,← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (32:ℝ)⁻¹) (by norm_num : (32:ℝ)⁻¹ < 1))
  filter_upwards [rate.eventually_lt_const (lt_min hh hε)] with m hm
  intro t
  have hdist : dist t.val (node m (cell m t)).val ≤ 1/(32:ℝ)^m := by
    change |t.val.val - (node m (cell m t)).val.val| ≤ _
    rcases cell_cover m t with he|⟨j,hj,lo,up⟩
    · simp [he.symm]
    · rw [hj,abs_of_nonneg (sub_nonneg.mpr lo)]
      have hu : ((j.val:ℝ)+1)/(32:ℝ)^m = (j.val:ℝ)/(32:ℝ)^m + 1/(32:ℝ)^m := add_div ..
      linarith
  refine ⟨t.val.property,(node m (cell m t)).val.property,
    hdist.trans (lt_min_iff.mp hm).1.le,?_⟩
  intro i
  exact (dist_le_pi_dist _ _ i).trans (hclose (hdist.trans_lt (lt_min_iff.mp hm).2)).le

/-- The oracle response curve evaluated at one data row. Its coefficient
and its mark both vary with the deterministic nuisance path. -/
noncomputable def oracleRow (θ : Interval → Fin d → ℝ) (a b : (Fin d → ℝ) → S → ℝ) (D : Set S) (Y : S → ℝ)
    (K : ℝ) (bound : ∀ (t : Interval) (s : S), |marked (a (θ t)) (b (θ t)) D Y t.val s| ≤ K) (s : S) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun t : Time => marked (a (θ t.val)) (b (θ t.val)) D Y t.val.val s) K (fun t => bound t.val s)

/-- Along a fixed continuous true parameter path, the scalar oracle
multiplier score converges conditionally in the supremum norm. Its
coefficients vary with both the true parameter and the threshold. -/
theorem oracle_score_curve_fclt {O : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) (hθ : Continuous θ)
    (a b : (Fin d → ℝ) → S → ℝ) (ma : ∀ x, Measurable (a x)) (mb : ∀ x, Measurable (b x))
    (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ s,
        |a x s-a z s| ≤ L*e ∧ |b x s-b z s| ≤ L*e)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ s ∈ D, |b x s| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (K : ℝ) (bound : ∀ (t : Interval) s, |marked (a (θ t)) (b (θ t)) D Y t.val s| ≤ K)
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (ν : Measure C(Interval,ℝ)) [IsProbabilityMeasure ν]
    (lawGrid : ∀ m, ∃ hV : Matrix.PosSemidef (popCov P (fun j s =>
      marked (a (θ (node m j).val)) (b (θ (node m j).val)) D Y (node m j).val.val s)),
      ν.map (fun f j => f (node m j).val) = gridGaussianLaw hV.sqrt) :
    let G := oracleRow θ a b D Y K bound
    VanishesInOuterProbability (fun _ => μ) (fun n d => lawGap (Q n)
      (pathSum (fun i : Fin n => G (W i.val d)) (w n)) (ν.map embed)) := by
  let G := oracleRow θ a b D Y K bound
  let X (n : ℕ) (o : O) := pathSum (fun i : Fin n => G (W i.val o)) (w n)
  have hX (n : ℕ) (o : O) (h : BLTest Path) : AEStronglyMeasurable (fun v => h.test (X n o v)) (Q n) :=
    (h.lip.continuous.measurable.comp (measurable_pathSum _ (w n) (hw n))).aestronglyMeasurable
  have mg (t : Time) : Measurable (fun s => G s t) := (ma _).add ((mb _).ite
    (hD.inter (measurableSet_le hY measurable_const)) measurable_const)
  have mem (t : Time) : MemLp (fun s => G s t) 2 P :=
    MemLp.of_bound (mg t).aestronglyMeasurable K (.of_forall fun s => bound t.val s)
  letI : IsProbabilityMeasure (ν.map embed) := isProbabilityMeasure_map measurable_embed.aemeasurable
  apply conditional_law_from_finite_grids (fun _ => μ) Q (ν.map embed) X hX
    (fun m => 32^m+1) (fun m => readGrid (node m)) (fun m => extendGrid (cell m))
    (fun m => readGrid_lipschitz _) (fun m => extendGrid_lipschitz _)
    (fun m => finite_grid μ P W mw ind same law G mg mem Q w hw hi hN m ν (lawGrid m))
  intro δ hδ κ hκ η hη
  obtain ⟨h,hh,osc⟩ := gaussian_score_outer_equicontinuity μ P W ind same law d a b D Y hD hY
    L B M hL hB hM coeff jump stripBound Q w hw hi hN hδ hκ
  obtain ⟨m,htarget,near⟩ := (((target_grid_tail ν δ hδ).eventually_lt_const hκ).and
    (curve_grid_near θ box hθ hh)).exists
  refine ⟨m,htarget.le,?_⟩
  filter_upwards [osc.eventually_lt_const hη] with n hn
  refine (measureReal_mono (μ := μ) ?_).trans hn.le
  intro o ho
  refine lt_of_lt_of_le ho (measureReal_mono (μ := Q n) ?_)
  intro v hv
  obtain ⟨t,ht⟩ := (grid_error_exceeds_iff (node m) (cell m) (X n o v) hδ.le).mp hv
  exact ⟨curveIndex θ box t,curveIndex θ box (node m (cell m t)),near t,by
    simpa only [X,pathSum_projection] using ht⟩

end DRSelection.OracleBootstrap
