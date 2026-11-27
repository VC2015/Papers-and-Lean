import DonskerNetSupport

/-! A tight ordinary Donsker law suffices to construct a Polish support and
uniformly reconstructing finite grids. Finitely many paths give each index a
bounded finite vector of values. Taking successively finer nets in these
finite-dimensional ranges recovers every path of a separable support. -/

open MeasureTheory Set Filter TopologicalSpace
open DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass.FiniteIndexNets

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- One sequence of finite index grids approximates every member of any
specified countable collection of bounded paths. -/
theorem exists_for_sequence (f : ℕ → (I →ᵇ ℝ)) :
    ∃ g : FiniteIndexNets I, ∀ j, f j ∈ g.approximable := by
  let v (m : ℕ) (i : I) (j : Fin (m+1)) := f j.val i
  let R (m : ℕ) := ∑ j : Fin (m+1), ‖f j.val‖
  have tb (m : ℕ) : TotallyBounded (range (v m)) := by
    apply TotallyBounded.subset (s₂:=Metric.closedBall 0 (R m)) _ (isCompact_closedBall _ _).totallyBounded
    rintro _ ⟨i,rfl⟩
    apply (dist_pi_le_iff (by dsimp [R]; positivity)).2
    intro j
    change dist (f j.val i) 0 ≤ R m
    rw [dist_zero_right]
    exact ((f j.val).norm_coe_le_norm _).trans
      (Finset.single_le_sum (fun (k : Fin (m+1)) _ => norm_nonneg (f k.val)) (Finset.mem_univ j))
  choose nets bound using fun m => exists_of_totallyBounded (v m) (tb m)
  let g : FiniteIndexNets I := ⟨fun m => (nets m).size m,fun m => (nets m).point m,fun m => (nets m).anchor m⟩
  refine ⟨g,?_⟩
  intro j
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop j,tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε]
    with m hj hm
  apply lt_of_le_of_lt _ hm
  have hp : (0:ℝ) ≤ 1/((m:ℝ)+1) := by positivity
  apply (BoundedContinuousFunction.dist_le hp).2
  intro i
  let k : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  change dist (f j (g.point m (g.anchor m i))) (f j i) ≤ _
  rw [dist_comm]
  exact (dist_le_pi_dist (v m i) (v m (g.point m (g.anchor m i))) k).trans (bound m m i).le

/-- Tightness of a path law supplies the complete separable grid support
required by the marginal-to-joint theorem. The constructed law pushes
forward to the original one on all bounded paths. -/
theorem exists_of_tight_law [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    (ν : Measure (I →ᵇ ℝ)) [IsProbabilityMeasure ν] (tight : IsTightMeasureSet {ν}) :
    ∃ (g : FiniteIndexNets I) (ρ : ProbabilityMeasure g.approximable), (ρ : Measure _).map g.support.view = ν := by
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have small (m : ℕ) := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight
    (ENNReal.ofReal (r m)) (ENNReal.ofReal_pos.mpr (by dsimp [r]; positivity))
  choose K compact mass using small
  have sep : IsSeparable (⋃ m, K m) := IsSeparable.iUnion fun m => (compact m).isSeparable
  obtain ⟨s,cs,hs⟩ := sep
  obtain ⟨f,hf⟩ := countable_iff_exists_subset_range.mp cs
  obtain ⟨g,hg⟩ := exists_for_sequence f
  have contained : ⋃ m, K m ⊆ g.approximable :=
    hs.trans <| g.isClosed_approximable.closure_subset_iff.mpr <| hf.trans <| range_subset_iff.mpr hg
  have lim : Tendsto (fun m => ENNReal.ofReal (r m)) atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have full : ∀ᵐ z ∂ν, z ∈ g.approximable := by
    apply ae_iff.mpr
    apply le_antisymm _ bot_le
    apply ge_of_tendsto lim
    apply Eventually.of_forall
    intro m
    exact (measure_mono (compl_subset_compl.mpr ((subset_iUnion K m).trans contained))).trans (mass m ν rfl)
  obtain ⟨ρ,hρ⟩ := g.exists_supported_law ν full
  exact ⟨g,ρ,hρ⟩

end DRSelection.TwoClass.FiniteIndexNets
