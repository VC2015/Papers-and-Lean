import UniformScoreConsistency
open Filter Set MeasureTheory
open scoped Topology
namespace DRSelection.StochasticZ
variable {I E : Type*} [TopologicalSpace I] [CompactSpace I] [T2Space I]
  [NormedAddCommGroup E]

/-- The graph of unique global maximizers projects closed parameter sets to
closed sets of thresholds, giving continuity even at boundary maximizers. -/
theorem continuous_unique_maximizer (K : Set E) (hK : IsCompact K)
    (Q : I × E → ℝ) (hQ : ContinuousOn Q (univ ×ˢ K)) (θ : I → E)
    (hk : ∀ i, θ i ∈ K)
    (hmax : ∀ i x, x ∈ K → Q (i,x) ≤ Q (i,θ i))
    (hu : ∀ i x, x ∈ K → Q (i,x) = Q (i,θ i) → x = θ i) : Continuous θ := by
  apply continuous_iff_isClosed.mpr
  intro C hC
  let B : Set (I × E) := univ ×ˢ (K ∩ C)
  have hB : IsCompact B := isCompact_univ.prod (hK.inter_right hC)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let U : Set B := ⋂ z : K, {p | Q (p.val.1,z.val) ≤ Q p.val}
  have hUc : IsClosed U := by
    apply isClosed_iInter
    intro z
    apply isClosed_le
    · exact hQ.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
        (fun _ => ⟨mem_univ _, z.prop⟩)
    · exact hQ.comp_continuous continuous_subtype_val (fun p => ⟨p.prop.1,p.prop.2.1⟩)
  have he : θ ⁻¹' C = (fun p : B => p.val.1) '' U := by
    ext i
    constructor
    · intro hi
      refine ⟨⟨(i,θ i),mem_univ _,hk i,hi⟩,mem_iInter.mpr (fun z => hmax i z z.prop),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have hge := mem_iInter.mp hp (⟨θ p.val.1,hk _⟩ : K)
      have hθ := hu _ _ p.prop.2.1 (le_antisymm (hmax _ _ p.prop.2.1) hge)
      change θ p.val.1 ∈ C
      rw [← hθ]
      exact p.prop.2.2
  rw [he]
  exact (hUc.isCompact.image (continuous_fst.comp continuous_subtype_val)).isClosed

/-- The analogous likelihood argument starts from approximate sample maximization.
Comparing each fitted value with the truth suffices, so the sample optimum may
occur at the boundary and its score need not yet vanish. -/
theorem uniform_consistency_of_maximization {A Ω : Type*} (l : Filter A) (P : A → OuterMeasure Ω)
    (K : Set E) (hK : IsCompact K) (Q : I × E → ℝ) (hQ : ContinuousOn Q (univ ×ˢ K))
    (θ : I → E) (hk : ∀ i, θ i ∈ K)
    (hmax : ∀ i x, x ∈ K → Q (i,x) ≤ Q (i,θ i))
    (hu : ∀ i x, x ∈ K → Q (i,x) = Q (i,θ i) → x = θ i)
    (sample : A × Ω → I → E → ℝ) (fit : A × Ω → I → E)
    (hfit : ∀ᶠ p in outerFilter l P, ∀ i, fit p i ∈ K)
    (hulln : ∀ δ : ℝ, 0 < δ → ∀ᶠ p in outerFilter l P,
      ∀ i x, x ∈ K → |sample p i x - Q (i,x)| < δ)
    (hopt : ∀ δ : ℝ, 0 < δ → ∀ᶠ p in outerFilter l P,
      ∀ i, sample p i (θ i) - sample p i (fit p i) < δ) :
    TendstoUniformly fit θ (outerFilter l P) := by
  have hc := continuous_unique_maximizer K hK Q hQ θ hk hmax hu
  let gap (p : I × E) := Q (p.1,θ p.1) - Q p
  have hgap : ContinuousOn gap (univ ×ˢ K) := by
    exact (hQ.comp_continuous (continuous_fst.prodMk (hc.comp continuous_fst))
      (fun p => ⟨mem_univ _,hk _⟩)).continuousOn.sub hQ
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,sep⟩ := uniform_score_gap K hK gap hgap θ (fun i => ⟨hk i,sub_self _⟩)
    (fun i x hx he => hu i x hx (sub_eq_zero.mp he).symm) hε
  have hq : 0 < δ/4 := by linarith
  filter_upwards [hfit,hulln (δ/4) hq,hopt (δ/4) hq] with p hp hL hO i
  rw [dist_comm]
  by_contra! hd
  have hg := sep i (fit p i) (hp i) hd
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ gap (i,fit p i) from sub_nonneg.mpr (hmax _ _ (hp i)))] at hg
  change δ ≤ Q (i,θ i) - Q (i,fit p i) at hg
  have h₁ := (abs_lt.mp (hL i (θ i) (hk i))).1
  have h₂ := (abs_lt.mp (hL i (fit p i) (hp i))).2
  linarith [hO i]

end DRSelection.StochasticZ
