import GaussianTargetLaw
import ProcessGrid
import ThresholdMesh
import Mathlib.Topology.ContinuousMap.Compact
/-! A common state space for empirical and multiplier paths. Bounded paths
are evaluated on a discrete copy of the unit interval. Continuous Gaussian
paths on the ordinary interval embed isometrically into this space. -/
open MeasureTheory Set Filter
open DRSelection.GaussianDyadic DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalPaths

structure Time where
  val : Interval

noncomputable instance : TopologicalSpace Time := ⊥
noncomputable instance : DiscreteTopology Time := ⟨rfl⟩

abbrev Path := Time →ᵇ ℝ
noncomputable instance : MeasurableSpace Path := borel _
noncomputable instance : BorelSpace Path := ⟨rfl⟩
noncomputable instance : MeasurableSpace C(Interval,ℝ) := borel _
noncomputable instance : BorelSpace C(Interval,ℝ) := ⟨rfl⟩

noncomputable def node (m : ℕ) (j : Fin (32^m+1)) : Time := ⟨gridNode m j.val (Nat.le_of_lt_succ j.isLt)⟩
noncomputable def cell (m : ℕ) (t : Time) : Fin (32^m+1) := ⟨index m t.val,Nat.lt_succ_of_le (index_le m t.val)⟩
noncomputable def project (m : ℕ) (z : Path) := extendGrid (cell m) (readGrid (node m) z)
noncomputable def embed (f : C(Interval,ℝ)) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun t => f t.val) ‖f‖
    (fun t => f.norm_coe_le_norm t.val)

theorem node_cell_anchor (m : ℕ) (t : Time) : (node m (cell m t)).val.val =
    ThresholdLimit.unitAnchor (32^m) t.val.val := by
  change (⌊(32:ℝ)^m * t.val.val⌋₊ : ℝ)/(32:ℝ)^m = _
  unfold ThresholdLimit.unitAnchor
  push_cast
  by_cases h : t.val.val=1
  · simp only [h,if_true,mul_one]
    have he : (32:ℝ)^m = ((32^m : ℕ):ℝ) := by norm_cast
    rw [he,Nat.floor_natCast,div_self]
    positivity
  · simp [h,mul_comm]

theorem cell_cover (m : ℕ) (t : Time) : t.val.val = (node m (cell m t)).val.val ∨
    ∃ j : Fin (32^m), (node m (cell m t)).val.val = (j.val:ℝ)/(32:ℝ)^m ∧
      t.val.val ∈ Ico ((j.val:ℝ)/(32:ℝ)^m) (((j.val:ℝ)+1)/(32:ℝ)^m) := by
  rw [node_cell_anchor]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    ThresholdLimit.unitAnchor_cover (m := 32^m) (by positivity) t.val.property

theorem lipschitz_project (m : ℕ) : LipschitzWith 1 (project m) := by
  simpa using (extendGrid_lipschitz (cell m)).comp (readGrid_lipschitz (node m))

theorem isometry_embed : Isometry embed := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t =>
      ContinuousMap.dist_apply_le_dist t.val
  · change dist (BoundedContinuousFunction.mkOfCompact f) (BoundedContinuousFunction.mkOfCompact g) ≤ _
    exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun t =>
      BoundedContinuousFunction.dist_coe_le_dist (f := embed f) (g := embed g) ⟨t⟩

theorem continuous_embed : Continuous embed := isometry_embed.continuous
theorem measurable_embed : Measurable embed := continuous_embed.measurable

theorem target_grid_tendsto (f : C(Interval,ℝ)) :
    Tendsto (fun m => project m (embed f)) atTop (𝓝 (embed f)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by linarith)
  have hs : Tendsto (fun m : ℕ => 1/(32:ℝ)^m) atTop (𝓝 0) := by
    simpa only [one_div,← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (32:ℝ)⁻¹) (by norm_num : (32:ℝ)⁻¹ < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually_lt_const hδ)
  refine ⟨N,fun m hm => lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith : 0 ≤ ε/2)).2 ?_) (by linarith)⟩
  intro t
  apply (hf _).le
  change |(node m (cell m t)).val.val - t.val.val| < δ
  rcases cell_cover m t with he|⟨j,hj,hlo,hhi⟩
  · simpa [he.symm] using hδ
  · rw [hj,abs_of_nonpos (sub_nonpos.mpr hlo)]
    have hu : ((j.val:ℝ)+1)/(32:ℝ)^m = (j.val:ℝ)/(32:ℝ)^m + 1/(32:ℝ)^m := add_div ..
    linarith [hN m hm]

theorem target_grid_tail (L : Measure C(Interval,ℝ)) [IsProbabilityMeasure L] (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun m => (L.map embed).real {z | δ < dist z (project m z)}) atTop (𝓝 0) := by
  let F (m : ℕ) (z : C(Interval,ℝ)) := dist (embed z) (project m (embed z))
  have lim : ∀ᵐ z ∂L, Tendsto (fun m => F m z) atTop (𝓝 0) := .of_forall (fun z => by
    simpa only [F,dist_self] using (tendsto_const_nhds (x := embed z)).dist (target_grid_tendsto z))
  have mF (m : ℕ) : Measurable (F m) :=
    (continuous_embed.dist ((lipschitz_project m).continuous.comp continuous_embed)).measurable
  have hm := (tendstoInMeasure_of_tendsto_ae (fun n => (mF n).aestronglyMeasurable) lim) δ hδ
  have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hm
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [ENNReal.toReal_zero] using ht)
  intro m
  have hS : MeasurableSet {z : Path | δ < dist z (project m z)} :=
    measurableSet_lt measurable_const (continuous_id.dist (lipschitz_project m).continuous).measurable
  rw [map_measureReal_apply measurable_embed hS]
  apply measureReal_mono (μ := L) (h₂ := measure_ne_top _ _)
  intro x hx
  change δ ≤ dist (F m x) 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (dist_nonneg : 0 ≤ F m x)]
  exact le_of_lt hx

end DRSelection.IntervalPaths
