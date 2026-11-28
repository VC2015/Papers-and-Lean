import ExtremalQR.RegressionTails

/-! # Uniformity in both spacing multipliers

The two multipliers can vary throughout compact intervals in Lemma 9.1(vi).
A compact space `U` indexes their possible pairs. Applying the moving-multiplier
result at each point of `U` and taking a finite cover gives one probability
threshold for every multiplier pair and every covariate.
-/
open Filter Set
open scoped Topology
namespace ExtremalQR.RegressionTails
open ExtremalQR.Classification ExtremalQR.Inversion ExtremalQR.Tails ExtremalQR.TailQuantiles

theorem compactSpacingRatios {U X : Type*} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace X] [CompactSpace X] {d : ℕ} {row : X → Fin d → ℝ}
    {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ} {K : X → ℝ}
    {μ : X} {b : ℝ → Fin d → ℝ} {Q : ℝ → ℝ}
    (D : Domain e F) (shift : SpacingShift D.shape) (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (hrow : Continuous row)
    (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (one : Fin d → ℝ) (intercept : ∀ x, designMap row one x = 1)
    (hQ : ∀ᶠ p in 𝓝[>] (0 : ℝ), QuantileCut F p (Q p))
    {l m : U → ℝ} (hL : Continuous l) (hM : Continuous m)
    (hl : ∀ u, 0 < l u) (hm : ∀ u, 0 < m u) (hne : ∀ u, m u ≠ 1) :
    ∀ ε > 0, ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ u x,
      dist ((D.shape (Real.log (l u))-D.shape 0)/(D.shape (Real.log (m u))-D.shape 0))
        (designMap row (b (l u*p)-b p) x / designMap row (b (m u*p)-b p) x) < ε := by
  let r := fun u => (D.shape (Real.log (l u))-D.shape 0)/(D.shape (Real.log (m u))-D.shape 0)
  let value := fun (t : ℝ × U) x => designMap row (b (l t.2*t.1)-b t.1) x /
    designMap row (b (m t.2*t.1)-b t.1) x
  have cont : Continuous r := by
    apply Continuous.div
    · exact (D.continuous.comp (hL.log (fun u => (hl u).ne'))).sub continuous_const
    · exact (D.continuous.comp (hM.log (fun u => (hm u).ne'))).sub continuous_const
    · intro u
      exact sub_ne_zero.mpr (D.mono.injective.ne (Real.log_ne_zero_of_pos_of_ne_one (hm u) (hne u)))
  intro ε hε
  let good : Set (ℝ × U) := {t | ∀ x, dist (r t.2) (value t x) < ε}
  have localGood (u : U) : good ∈ (𝓝[>] (0:ℝ)) ×ˢ 𝓝 u := by
    let L := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 u
    have h := conditionalSpacingRatios (L := L) D shift model rank hrow B bound one intercept
      (p := Prod.fst) tendsto_fst (hM.continuousAt.tendsto.comp tendsto_snd)
      (hm u) (hne u) (hL.continuousAt.tendsto.comp tendsto_snd) (hl u) hQ
    have hc : Tendsto (fun t : ℝ × U => r t.2) L (𝓝 (r u)) := cont.continuousAt.tendsto.comp tendsto_snd
    filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos hε),
      (Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε))] with t ht hw
    intro x
    have hx : dist (r u) (value t x) < ε/2 := ht x
    exact (dist_triangle (r t.2) (r u) (value t x)).trans_lt (by linarith)
  have hg := (isCompact_univ : IsCompact (univ : Set U)).mem_prod_nhdsSet_of_forall
    (s := good) (fun u _ => localGood u)
  rw [nhdsSet_univ] at hg
  obtain ⟨s, hs, hg'⟩ := mem_prod_iff_left.mp hg
  have hall : ∀ u, ∀ p ∈ s, (p,u) ∈ good := by simpa using hg'
  filter_upwards [hs] with p hp
  exact fun u => hall u p hp

end ExtremalQR.RegressionTails
