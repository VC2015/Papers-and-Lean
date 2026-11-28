import ExtremalQR.MarkedUnionRates

/-! The scalar Poisson void limit used in Theorem 4.1. The two sampling
clauses give the same intensity on the finite unions in Section 9.4. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

/-- Conditions (a)–(c) of Lemma 9.4 for the indicators of one chosen
test set. The block sequences and mixing envelope may depend on that set. -/
def MeyerConditions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → ℕ → Set Ω) : Prop :=
  ∃ (p q : ℕ → ℕ) (α : ℕ → ℝ) (r : ℝ),
    (∀ n, 0 < p n) ∧
    Tendsto (fun n => (q n:ℝ)/p n) atTop (𝓝 0) ∧
    Tendsto (fun n => (p (n+1):ℝ)/p n) atTop (𝓝 1) ∧
    (∀ n, 0 ≤ α n) ∧ 1 ≤ r ∧
    Tendsto (fun n : ℕ => (n:ℝ)^r * α n) atTop (𝓝 0) ∧
    let t := fun n => n*(p n+q n)
    (∀ n k U, MeasurableSet[hitField (A (t n)) (Iic k)] U →
      ∀ V, MeasurableSet[hitField (A (t n)) (Ici (k+q n))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α n) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*∑ l ∈ Finset.range (p n),
      ((p n-(l+1):ℕ):ℝ)*P.real (A (t n) 0 ∩ A (t n) (l+1))) atTop (𝓝 0)

/-- For the actual response and design observations, R1 and the reference
tail law determine the exponent. The dependent proof uses stationarity
and the Meyer assumptions on these hits. Neither a void limit nor a
shared-observation interpolation estimate is an input. -/
theorem regression_union_void {Ω D ι : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (J : Finset ι) (b : ι → MarkedBand D)
    (disjoint : PairwiseDisjoint (J : Set ι) (fun j => (b j).region A.shape)) :
    let cut := fun n s => A.center (q n)+A.scale (q n)*A.shape s
    let B := fun n => ⋃ j ∈ J, (b j).region (cut n)
    let hits := fun n i => Z i ⁻¹' B n
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      MeyerConditions P hits)) →
    Tendsto (fun n => P.real (chunkVoid (hits n) 0 n)) atTop
      (𝓝 (Real.exp (-(∑ j ∈ J, (b j).mass μ K)))) := by
  intro cut B hits sampling
  obtain ⟨endpoint,rate⟩ := domain_marked_union ν μ G mG conditional A r q hq K H bounded r1 J b disjoint
  have row : MarkedRows cut B := marked_union_rows J b cut
  rcases sampling with independent | ⟨stationary,conditions⟩
  · exact independent_marked_void P ν Z marg independent B (fun n => row.meas n) _ rate
  · obtain ⟨p,g,α,power,hp,gap,succ,nn,hr,decay,mix,pairs⟩ := conditions
    exact stationary_marked_void P ν Z marg stationary cut (fun v M hm => ⟨_,endpoint v M hm⟩)
      B row _ rate p g hp gap succ α nn power hr decay mix pairs

end
end ExtremalQR.PointProcess
