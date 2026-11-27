import DonskerNetApprox

/-! A totally bounded index semimetric supplies finite nets. A probability
law carried by uniformly continuous paths can then be represented on a
separable complete supremum-norm space, as required in the joint CLT. -/

open MeasureTheory Set Filter TopologicalSpace
open DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.TwoClass

/-- Finite representatives at each resolution and the representative assigned
to each index. No topological structure is imposed on the set of labels. -/
structure FiniteIndexNets (I : Type*) where
  size : ℕ → ℕ
  point : ∀ m, Fin (size m) → I
  anchor : ∀ m, I → Fin (size m)

namespace FiniteIndexNets

/-- Construct finite nets with representatives in the original index set.
The map into a pseudometric space can identify different functions, as an
L² semimetric does when they agree almost surely. -/
theorem exists_of_totallyBounded {I T : Type*} [PseudoMetricSpace T]
    (ι : I → T) (tb : TotallyBounded (range ι)) :
    ∃ g : FiniteIndexNets I, ∀ m i, dist (ι i) (ι (g.point m (g.anchor m i))) < 1/((m:ℝ)+1) := by
  classical
  have atScale (ε : ℝ) (hε : 0 < ε) :
      ∃ (k : ℕ) (p : Fin k → I) (a : I → Fin k), ∀ i, dist (ι i) (ι (p (a i))) < ε := by
    obtain ⟨s,hs,hf,cover⟩ := tb.exists_subset (Metric.dist_mem_uniformity hε)
    letI : Fintype s := hf.fintype
    let e := Fintype.equivFin s
    have points (x : s) : ∃ i, ι i = x.val := hs x.property
    choose p hp using points
    have centers (i : I) : ∃ z : s, dist (ι i) z.val < ε := by
      obtain ⟨x,hx⟩ := mem_iUnion.mp (cover (mem_range_self i))
      obtain ⟨hsx,hclose⟩ := mem_iUnion.mp hx
      exact ⟨⟨x,hsx⟩,hclose⟩
    choose a ha using centers
    refine ⟨_,fun j => p (e.symm j),fun i => e (a i),?_⟩
    intro i
    simpa only [Equiv.symm_apply_apply,hp] using ha i
  have grids (m : ℕ) := atScale (1/((m:ℝ)+1)) (by positivity)
  choose k p a cover using grids
  exact ⟨⟨k,p,a⟩,cover⟩

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (g : FiniteIndexNets I)

/-- The subset of paths reconstructed uniformly by these nets. -/
def approximable : Set (I →ᵇ ℝ) :=
  {z | Tendsto (fun m => extendGrid (g.anchor m) (readGrid (g.point m) z)) atTop (𝓝 z)}

theorem isClosed_approximable : IsClosed g.approximable := by
  let J m := extendGrid (g.anchor m) ∘ readGrid (g.point m)
  have hJ m : LipschitzWith 1 (J m) := by
    simpa using (extendGrid_lipschitz (g.anchor m)).comp (readGrid_lipschitz (g.point m))
  apply isClosed_of_closure_subset
  intro z hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨v,hv,hvclose⟩ := Metric.mem_closure_iff.mp hz (ε/3) h3
  filter_upwards [Metric.tendsto_nhds.mp hv (ε/3) h3] with m hm
  have h := (hJ m).dist_le_mul z v
  simp only [NNReal.coe_one,one_mul] at h
  change dist (J m v) v < ε/3 at hm
  change dist (J m z) z < ε
  linarith [dist_triangle (J m z) (J m v) z, dist_triangle_right (J m v) z v]

theorem isSeparable_approximable : IsSeparable g.approximable := by
  let U := ⋃ m, Set.range (extendGrid (g.anchor m))
  have sep : IsSeparable U := IsSeparable.iUnion fun m =>
    isSeparable_range (extendGrid_lipschitz (g.anchor m)).continuous
  refine sep.closure.mono ?_
  intro z hz
  exact mem_closure_of_tendsto hz (Eventually.of_forall fun m =>
    mem_iUnion.mpr ⟨m,mem_range_self (readGrid (g.point m) z)⟩)

instance : CompleteSpace g.approximable := g.isClosed_approximable.completeSpace_coe
instance : SecondCountableTopology g.approximable := g.isSeparable_approximable.secondCountableTopology

/-- The support required by the two-class CLT, constructed from the nets. -/
noncomputable def support : GridSupport I g.approximable where
  size := g.size
  point := g.point
  anchor := g.anchor
  view := Subtype.val
  continuous_view := continuous_subtype_val
  injective_view := Subtype.val_injective
  approx := fun z => z.property

/-- Uniform continuity in the index semimetric makes reconstruction converge
in the supremum norm, even when distinct labels have distance zero. -/
theorem mem_approximable {T : Type*} [PseudoMetricSpace T] (ι : I → T)
    (mesh : ∀ m i, dist (ι i) (ι (g.point m (g.anchor m i))) < 1/((m:ℝ)+1))
    (z : I →ᵇ ℝ) (uc : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ i j, dist (ι i) (ι j) < δ → dist (z i) (z j) < ε) :
    z ∈ g.approximable := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,uniform⟩ := uc (ε/2) (half_pos hε)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with m hm
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).2
  intro i
  change dist (z (g.point m (g.anchor m i))) (z i) ≤ ε/2
  rw [dist_comm]
  exact (uniform i _ ((mesh m i).trans hm)).le

/-- Realize the original path law on the separable complete space used by
the finite-grid construction, preserving the measure itself after inclusion. -/
theorem exists_supported_law [MeasurableSpace (I →ᵇ ℝ)] [BorelSpace (I →ᵇ ℝ)]
    (ν : Measure (I →ᵇ ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, z ∈ g.approximable) :
    ∃ ρ : ProbabilityMeasure g.approximable, (ρ : Measure _).map g.support.view = ν := by
  let s := g.approximable
  have hm := g.isClosed_approximable.measurableSet
  have prob := (MeasurableEmbedding.subtype_coe hm).isProbabilityMeasure_comap (μ:=ν)
    (by simpa only [Subtype.range_val] using hν)
  refine ⟨⟨ν.comap (Subtype.val : s → _),prob⟩,?_⟩
  change (ν.comap (Subtype.val : s → _)).map Subtype.val = ν
  rw [map_comap_subtype_coe hm,Measure.restrict_eq_self_of_ae_mem hν]

end FiniteIndexNets
end DRSelection.TwoClass
