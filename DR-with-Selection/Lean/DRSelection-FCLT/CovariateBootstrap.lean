import CovariateOrdinary
import JointOracleBootstrap

/-! The same Gaussian multiplier on each data row resamples the scores and
the covariate moments together. A constant-in-time covariate response adds
no time oscillation to the process, irrespective of its range. -/
open MeasureTheory ProbabilityTheory Set Filter
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.Inference
open DRSelection.Inference.GridConsistency DRSelection.OracleBootstrap DRSelection.VectorIntervalGrid
open DRSelection.FCLT.Chaining DRSelection.JointScore DRSelection.JointBootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.ScoreCovariates
variable {S O : Type*} [MeasurableSpace S] [MeasurableSpace O]

theorem coordinate_multiplier_approx (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (ind : Pairwise (fun i j => IndepFun (W i) (W j) μ))
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (base : IdentDistrib (W 0) id μ P)
    {p : ℕ} (g : Coordinate p S P) {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) {δ κ : ℝ} (hδ : 0<δ) (hκ : 0<κ) :
    let X := fun (n : ℕ) (o : O) => pathSum (fun i : Fin n => g.response (W i.val o)) (w n)
    ∀ᶠ m : ℕ in atTop, Tendsto (fun n => μ.real {o |
      κ < (Q n).real {v | δ < dist (X n o v) (project m (X n o v))}}) atTop (𝓝 0) := by
  intro X
  cases g with
  | score G =>
    obtain ⟨r,hr,lim⟩ := gaussian_score_outer_equicontinuity μ P W ind same base p G.a G.b G.D G.Y G.hD G.hY
      G.L G.B G.M G.hL G.hB G.hM G.lip G.jump G.stripBound Q w hw hi hN hδ hκ
    filter_upwards [curve_grid_near G.θ G.box G.curve.continuous hr] with m near
    apply squeeze_zero (fun _ => measureReal_nonneg) _ lim
    intro n
    apply measureReal_mono (μ:=μ) (h₂:=measure_ne_top _ _)
    intro o ho
    refine lt_of_lt_of_le ho (measureReal_mono (μ:=Q n) (h₂:=measure_ne_top _ _) ?_)
    intro v hv
    obtain ⟨t,ht⟩ := (grid_error_exceeds_iff (node m) (cell m) (X n o v) hδ.le).mp hv
    refine ⟨curveIndex G.θ G.box t,curveIndex G.θ G.box (node m (cell m t)),near t,?_⟩
    simpa only [X,pathSum_projection] using ht
  | moment f hm hlp =>
    apply Eventually.of_forall
    intro m
    have eq (n : ℕ) (o : O) (v : V n) : project m (X n o v) = X n o v := by
      ext t
      let fpath := fun (i : Fin n) => BoundedContinuousFunction.const Time (f (W i.val o))
      change pathSum fpath (w n) v (node m (cell m t)) = pathSum fpath (w n) v t
      rw [pathSum_projection,pathSum_projection]
      rfl
    simpa only [eq,dist_self,not_lt.mpr hδ.le,setOf_false,measureReal_empty,not_lt.mpr hκ.le] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

variable {d : ℕ} {p : Fin d → ℕ}

noncomputable def multiplierPaths (P : Measure S) (g : (i : Fin d) → Coordinate (p i) S P)
    (W : ℕ → O → S) (n : ℕ) (o : O) {V : Type*} (w : Fin n → V → ℝ) : V → Fin d → Path :=
  jointPathSum (fun c (i : Fin n) => (g c).response (W i.val o)) w

theorem conditional_to (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ) (law : ∀ i, μ.map (W i) = P)
    (g : (i : Fin d) → Coordinate (p i) S P) {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (ν : ProbabilityMeasure (Fin d → C(Interval,ℝ))) (marg : Marginals P g ν) :
    VanishesInOuterProbability (fun _ => μ) (fun n o =>
      lawGap (Q n) (multiplierPaths P g W n o (w n)) ((ν : Measure _).map (vectorEmbed d))) := by
  let L : Measure (Fin d → C(Interval,ℝ)) := ν
  let X n o := multiplierPaths P g W n o (w n)
  have ind : Pairwise (fun i j => IndepFun (W i) (W j) μ) := fun _ _ h => iid.indepFun h
  have same (i : ℕ) : IdentDistrib (W i) (W 0) μ μ :=
    ⟨(mw i).aemeasurable,(mw 0).aemeasurable,(law i).trans (law 0).symm⟩
  have base : IdentDistrib (W 0) id μ P := ⟨(mw 0).aemeasurable,aemeasurable_id,by simp [law]⟩
  have hX n (o : O) (h : BLTest (Fin d → Path)) : AEStronglyMeasurable (fun v => h.test (X n o v)) (Q n) :=
    (h.lip.continuous.measurable.comp (measurable_jointPathSum _ (w n) (hw n))).aestronglyMeasurable
  letI : IsProbabilityMeasure (L.map (vectorEmbed d)) := isProbabilityMeasure_map (vectorEmbed_continuous d).measurable.aemeasurable
  apply conditional_law_from_finite_grids (fun _ => μ) Q (L.map (vectorEmbed d)) X hX
    (fun m => d*(32^m+1)) (read d) (extend d) (read_lipschitz d) (extend_lipschitz d)
  · intro m
    apply joint_finite_grid μ P W mw ind same base (fun c => (g c).response)
    · intro c t
      simpa only [Coordinate.response_apply] using (g c).measurable t.val
    · intro c t
      simpa only [Coordinate.response_apply] using (g c).lp t.val
    · exact hw
    · exact hi
    · exact hN
    · have rows : (fun (j : Fin (d*(32^m+1))) s => (g (unpack d m j).1).response s (node m (unpack d m j).2)) =
          (fun j => (g (unpack d m j).1).eval (node m (unpack d m j).2).val) :=
          funext fun j => funext fun s => Coordinate.response_apply _ s _
      rw [rows]
      let ψ (j : Fin (d*(32^m+1))) := (g (unpack d m j).1).eval (node m (unpack d m j).2).val
      let mg := fun j => (g (unpack d m j).1).measurable (node m (unpack d m j).2).val
      let h2 := fun j => (g (unpack d m j).1).lp (node m (unpack d m j).2).val
      let hps := popCov_psd P ψ mg h2
      exact ⟨hps,(marg _ (fun j => (unpack d m j).1) (fun j => (node m (unpack d m j).2).val)).trans
        (jointGridLaw_eq P ψ mg h2 hps)⟩
  · intro δ hδ κ hκ η hη
    let F (n : ℕ) (o : O) (c : Fin d) (v : V n) := X n o v c
    let E (m n : ℕ) (o : O) (c : Fin d) := {v | δ < dist (F n o c v) (project m (F n o c v))}
    have approx (c : Fin d) : ∀ᶠ m : ℕ in atTop,
        Tendsto (fun n => μ.real {o | κ/((d:ℝ)+1) < (Q n).real (E m n o c)}) atTop (𝓝 0) :=
      coordinate_multiplier_approx μ P W ind same base (g c) Q w hw hi hN hδ (by positivity)
    obtain ⟨m,target,near⟩ := (((VectorIntervalGrid.target_grid_tail d L δ hδ).eventually_lt_const hκ).and
      (Filter.eventually_all.mpr approx)).exists
    let A (n : ℕ) (o : O) := {v | δ < dist (X n o v) (extend d m (read d m (X n o v)))}
    have cover (n o) : A n o ⊆ ⋃ c, E m n o c := by
      intro v hv
      obtain ⟨c,hc⟩ := grid_error_subset d m (X n o v) hδ.le hv
      exact mem_iUnion.mpr ⟨c,hc⟩
    refine ⟨m,target.le,?_⟩
    filter_upwards [(finite_outer_tail μ Q d (E m) A cover hκ near).eventually_lt_const hη] with n hn
    exact hn.le

end DRSelection.ScoreCovariates
