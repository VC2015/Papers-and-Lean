import StochasticZ
import Mathlib.Topology.Order.Compact

/-! Uniform consistency of approximate roots of the empirical estimating equations. -/
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace DRSelection.StochasticZ
variable {I E F : Type*} [TopologicalSpace I] [CompactSpace I] [T2Space I]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A jointly continuous score restricted to a compact parameter set has a
continuous root function whenever each threshold has exactly one root. -/
theorem continuous_unique_root (K : Set E) (hK : IsCompact K)
    (score : I × E → F) (hs : ContinuousOn score (univ ×ˢ K)) (θ : I → E)
    (hθ : ∀ i, θ i ∈ K ∧ score (i,θ i) = 0)
    (hu : ∀ i x, x ∈ K → score (i,x) = 0 → x = θ i) : Continuous θ := by
  apply continuous_iff_isClosed.mpr
  intro C hC
  let B : Set (I × E) := (univ ×ˢ (K ∩ C)) ∩ score ⁻¹' {0}
  have hbase : IsCompact ((univ : Set I) ×ˢ (K ∩ C)) := isCompact_univ.prod (hK.inter_right hC)
  have hsmall : (univ : Set I) ×ˢ (K ∩ C) ⊆ univ ×ˢ K := fun _ h => ⟨h.1,h.2.1⟩
  have hcomp : IsCompact B :=
    hbase.of_isClosed_subset ((hs.mono hsmall).preimage_isClosed_of_isClosed hbase.isClosed isClosed_singleton) inter_subset_left
  have heq : θ ⁻¹' C = Prod.fst '' B := by
    ext i
    constructor
    · intro hi
      exact ⟨(i,θ i), ⟨⟨mem_univ _,(hθ i).1,hi⟩,(hθ i).2⟩,rfl⟩
    · rintro ⟨⟨j,x⟩,hx,rfl⟩
      have he := hu j x hx.1.2.1 hx.2
      exact he ▸ hx.1.2.2
  rw [heq]
  exact (hcomp.image continuous_fst).isClosed

/-- Compactness and uniqueness give a uniform score gap outside every
positive-radius neighborhood of the entire root curve. -/
theorem uniform_score_gap (K : Set E) (hK : IsCompact K)
    (score : I × E → F) (hs : ContinuousOn score (univ ×ˢ K)) (θ : I → E)
    (hθ : ∀ i, θ i ∈ K ∧ score (i,θ i) = 0)
    (hu : ∀ i x, x ∈ K → score (i,x) = 0 → x = θ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i x, x ∈ K → ε ≤ dist x (θ i) → δ ≤ ‖score (i,x)‖ := by
  have hc := continuous_unique_root K hK score hs θ hθ hu
  let B : Set (I × E) := (univ ×ˢ K) ∩ {p | ε ≤ dist p.2 (θ p.1)}
  have hb : IsCompact B := (isCompact_univ.prod hK).inter_right
    (isClosed_le continuous_const (continuous_snd.dist (hc.comp continuous_fst)))
  by_cases hn : B.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hb.exists_isMinOn hn (hs.norm.mono inter_subset_left)
    have hpos : 0 < ‖score p‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have he := hu p.1 p.2 hp.1.2 hz
      have hd := hp.2
      change ε ≤ dist p.2 (θ p.1) at hd
      rw [he, dist_self] at hd
      exact (not_le.mpr hε) hd
    exact ⟨_,hpos,fun i x hx hd => hmin ⟨⟨mem_univ _,hx⟩,hd⟩⟩
  · exact ⟨1,zero_lt_one,fun i x hx hd => (hn ⟨(i,x),⟨mem_univ _,hx⟩,hd⟩).elim⟩

/-- Uniform convergence of the score and uniformly vanishing equation
residuals give consistency in outer probability. Sample paths may be arbitrary
functions of the threshold and of the observations. -/
theorem uniform_consistency_of_score {A Ω : Type*} (l : Filter A) (P : A → OuterMeasure Ω)
    (K : Set E) (hK : IsCompact K) (score : I × E → F)
    (hs : ContinuousOn score (univ ×ˢ K)) (θ : I → E)
    (hθ : ∀ i, θ i ∈ K ∧ score (i,θ i) = 0)
    (hu : ∀ i x, x ∈ K → score (i,x) = 0 → x = θ i)
    (sample : A × Ω → I → E → F) (fit : A × Ω → I → E)
    (hfit : ∀ᶠ p in outerFilter l P, ∀ i, fit p i ∈ K)
    (hulln : ∀ δ : ℝ, 0 < δ → ∀ᶠ p in outerFilter l P,
      ∀ i x, x ∈ K → dist (sample p i x) (score (i,x)) < δ)
    (hres : ∀ δ : ℝ, 0 < δ → ∀ᶠ p in outerFilter l P, ∀ i, ‖sample p i (fit p i)‖ < δ) :
    TendstoUniformly fit θ (outerFilter l P) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hgap⟩ := uniform_score_gap K hK score hs θ hθ hu hε
  filter_upwards [hfit,hulln (δ/2) (half_pos hδ),hres (δ/2) (half_pos hδ)] with p hp hL hR i
  rw [dist_comm]
  by_contra! hd
  have hg := hgap i (fit p i) (hp i) hd
  have ht := dist_triangle (score (i,fit p i)) (sample p i (fit p i)) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (score _)] at ht
  linarith [hL i (fit p i) (hp i),hR i]

omit [CompactSpace I] [T2Space I] in
/-- For bounded continuous sample paths, the uniform conclusion is exactly
convergence in the norm topology used by the stochastic Z expansion. -/
theorem path_tendsto_of_uniform {A : Type*} {l : Filter A} (fit : A → I →ᵇ E) (θ : I →ᵇ E)
    (h : TendstoUniformly (fun p i => fit p i) θ l) : Tendsto fit l (𝓝 θ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos hε)] with p hp
  refine ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr ?_).trans_lt (half_lt_self hε)
  intro i
  rw [dist_comm]
  exact (hp i).le

end DRSelection.StochasticZ
