import DonskerNetTight
import VectorPathConditionalDelta
import PointwisePathInverse

/-! The marginal tight tangent sets give compact tangent sets for the joint
law. The limiting covariate bridge is uniformly continuous for its L² index
semimetric because close indices have small mean-square increments. -/
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction ENNReal
noncomputable section
namespace DRSelection.HadamardDelta

/-- High-mass compact subsets of the marginal tangent spaces give a
high-mass compact subset of the transformed joint tangent space. -/
theorem tightIn_product_image {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (E × F)] [BorelSpace (E × F)] [MeasurableSpace G] [BorelSpace G]
    (ν : ProbabilityMeasure (E × F)) (L : E × F → G) (hL : Continuous L)
    (T₁ : Set E) (T₂ : Set F) (T : Set G)
    (h1 : TightIn (ν.map continuous_fst.measurable.aemeasurable) T₁)
    (h2 : TightIn (ν.map continuous_snd.measurable.aemeasurable) T₂)
    (maps : Set.MapsTo L (T₁ ×ˢ T₂) T) : TightIn (ν.map hL.measurable.aemeasurable) T := by
  intro η hη
  have hp := ENNReal.half_pos hη.ne'
  obtain ⟨K,hK,KT,mK⟩ := h1 (η/2) hp
  obtain ⟨C,hC,CT,mC⟩ := h2 (η/2) hp
  have hLKC := (hK.prod hC).image hL
  refine ⟨L '' (K ×ˢ C),hLKC,image_subset_iff.mpr (fun p hp => maps ⟨KT hp.1,CT hp.2⟩),?_⟩
  rw [ProbabilityMeasure.map_apply' _ _ hLKC.isClosed.measurableSet.compl]
  rw [ProbabilityMeasure.map_apply' _ _ hK.isClosed.measurableSet.compl] at mK
  rw [ProbabilityMeasure.map_apply' _ _ hC.isClosed.measurableSet.compl] at mC
  refine le_trans (measure_mono ?_) (measure_union_le (Prod.fst ⁻¹' Kᶜ) (Prod.snd ⁻¹' Cᶜ)) |>.trans_lt ?_
  · intro p hp
    by_cases h : p.1 ∈ K
    · right
      exact fun hc => hp ⟨p,⟨h,hc⟩,rfl⟩
    · exact Or.inl h
  · simpa only [ENNReal.add_halves] using ENNReal.add_lt_add mK mC

/-- Uniform continuity of a bounded path for the supplied semimetric on
index labels. The space of all bounded paths retains the supremum norm. -/
def uniformIndexPaths {I : Type*} [TopologicalSpace I] (d : I → I → ℝ) : Set (I →ᵇ ℝ) :=
  {z | ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ i j, d i j < δ → dist (z i) (z j) < ε}

theorem isClosed_uniformIndexPaths {I : Type*} [TopologicalSpace I] (d : I → I → ℝ) :
    IsClosed (uniformIndexPaths d) := by
  apply isClosed_of_closure_subset
  intro z hz ε hε
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨v,hv,near⟩ := Metric.mem_closure_iff.mp hz (ε/3) h3
  obtain ⟨δ,hδ,hvδ⟩ := hv (ε/3) h3
  refine ⟨δ,hδ,?_⟩
  intro i j hij
  have hi := (BoundedContinuousFunction.dist_coe_le_dist (f:=z) (g:=v) i).trans_lt near
  have hj := (BoundedContinuousFunction.dist_coe_le_dist (f:=z) (g:=v) j).trans_lt near
  linarith [dist_triangle (z i) (v i) (z j),dist_triangle_right (v i) (z j) (v j),hvδ i j hij]

/-- In a second-countable metric space, almost every point has positive
measure in every ball. A countable union of null open balls covers the
exceptional set. -/
theorem ae_every_ball_positive {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (ν : Measure E) :
    ∀ᵐ x ∂ν, ∀ r > (0:ℝ), 0 < ν (Metric.ball x r) := by
  classical
  let bad := {x : E | ¬∀ r > (0:ℝ), 0 < ν (Metric.ball x r)}
  have fail (x : bad) : ∃ r > (0:ℝ), ν (Metric.ball (x:E) r) = 0 := by
    have nh := x.property
    change ¬∀ r > (0:ℝ), 0 < ν (Metric.ball (x:E) r) at nh
    push_neg at nh
    obtain ⟨r,hr,h⟩ := nh
    exact ⟨r,hr,le_antisymm h bot_le⟩
  choose rad pos null using fail
  let U (x : bad) := Metric.ball (x:E) (rad x)
  obtain ⟨u,cu,sub⟩ := (HereditarilyLindelof_LindelofSets bad).elim_countable_subcover
    U (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (pos _)⟩)
  exact ae_iff.mpr (measure_mono_null sub ((measure_biUnion_null_iff cu).mpr (fun x _ => null x)))

/-- Positive probability in a neighborhood of a path converts the increment
second-moment bound into pointwise uniform continuity of that path. -/
theorem uniformIndexPaths_of_positive_balls {I : Type*} [TopologicalSpace I]
    [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    (ν : Measure (I →ᵇ ℝ)) [IsProbabilityMeasure ν] (d : I → I → ℝ) (dn : ∀ i j, 0 ≤ d i j)
    (mi : ∀ i j, Integrable (fun z : I →ᵇ ℝ => (z i - z j)^2) ν)
    (moment : ∀ i j, (∫ z : I →ᵇ ℝ, (z i - z j)^2 ∂ν) ≤ (d i j)^2)
    (z : I →ᵇ ℝ) (positive : ∀ r > (0:ℝ), 0 < ν (Metric.ball z r)) : z ∈ uniformIndexPaths d := by
  intro ε hε
  let B := Metric.ball z (ε/4)
  have rpos : 0 < ε/4 := by linarith
  have mass : 0 < ν.real B := ENNReal.toReal_pos (positive _ rpos).ne' (measure_ne_top _ _)
  let δ := Real.sqrt ((ε/2)^2 * ν.real B)
  have hp : 0 < δ := Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos (half_pos hε)) mass)
  refine ⟨δ,hp,?_⟩
  intro i j hij
  by_contra! apart
  let V (x : I →ᵇ ℝ) := (x i - x j)^2
  have incl : B ⊆ {x : I →ᵇ ℝ | (ε/2)^2 ≤ V x} := by
    intro x hx
    have hd : dist x z < ε/4 := hx
    have hi := (BoundedContinuousFunction.dist_coe_le_dist (f:=x) (g:=z) i).trans_lt hd
    have hj := (BoundedContinuousFunction.dist_coe_le_dist (f:=x) (g:=z) j).trans_lt hd
    rw [dist_comm (x j) (z j)] at hj
    have big : ε/2 ≤ dist (x i) (x j) := by
      linarith [dist_triangle (z i) (x i) (z j),dist_triangle (x i) (x j) (z j),dist_comm (z i) (x i),dist_comm (x j) (z j)]
    have sq := pow_le_pow_left₀ (half_pos hε).le big 2
    simpa only [Real.dist_eq,sq_abs,V] using sq
  have mk := mul_meas_ge_le_integral_of_nonneg (μ:=ν) (ae_of_all _ (fun x => sq_nonneg (x i - x j))) (mi i j) ((ε/2)^2)
  have lower := (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=ν) incl) (sq_nonneg (ε/2))).trans mk
  have sqδ : δ^2 = (ε/2)^2 * ν.real B := Real.sq_sqrt (mul_nonneg (sq_nonneg _) mass.le)
  nlinarith [moment i j, mul_pos (sub_pos.mpr hij) (add_pos_of_nonneg_of_pos (dn i j) hp)]

set_option maxHeartbeats 650000 in
/-- For a tight law on bounded paths the increment bound supplies compact
sets of L²-uniformly continuous paths of arbitrarily high probability. -/
theorem tightIn_uniform_index {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    (ν : ProbabilityMeasure (I →ᵇ ℝ)) (tight : IsTightMeasureSet {(ν : Measure (I →ᵇ ℝ))})
    (d : I → I → ℝ) (dn : ∀ i j, 0 ≤ d i j)
    (mi : ∀ i j, Integrable (fun z : I →ᵇ ℝ => (z i - z j)^2) (ν : Measure _))
    (moment : ∀ i j, (∫ z : I →ᵇ ℝ, (z i - z j)^2 ∂(ν : Measure _)) ≤ (d i j)^2) :
    TightIn ν (uniformIndexPaths d) := by
  obtain ⟨g,ρ,eq⟩ := TwoClass.FiniteIndexNets.exists_of_tight_law (I:=I) (ν : Measure (I →ᵇ ℝ)) tight
  have aeρ : ∀ᵐ e ∂(ρ : Measure _), g.support.view e ∈ uniformIndexPaths d := by
    filter_upwards [ae_every_ball_positive (E:=g.approximable) (ρ : Measure g.approximable)] with e he
    apply uniformIndexPaths_of_positive_balls (ν : Measure _) d dn mi moment (g.support.view e)
    intro r hr
    rw [← eq,Measure.map_apply g.support.continuous_view.measurable Metric.isOpen_ball.measurableSet]
    exact he r hr
  have closed := isClosed_uniformIndexPaths d
  have aeν : ∀ᵐ z ∂(ν : Measure _), z ∈ uniformIndexPaths d := by
    rw [← eq]
    exact (ae_map_iff g.support.continuous_view.measurable.aemeasurable closed.measurableSet).mpr aeρ
  intro η hη
  obtain ⟨τ,hτ,ltη⟩ := exists_between hη
  obtain ⟨K,compact,hK⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp tight τ hτ
  refine ⟨K ∩ uniformIndexPaths d,compact.inter_right closed,inter_subset_right,?_⟩
  have null := ae_iff.mp aeν
  rw [compl_inter]
  exact ((measure_union_le _ _).trans_eq (by rw [show (ν : Measure _) (uniformIndexPaths d)ᶜ = 0 from null,add_zero])).trans_lt
    ((hK _ rfl).trans_lt ltη)

end DRSelection.HadamardDelta
