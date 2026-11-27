import Init

namespace DRSelection.Endpoint

/-!
At fixed marginal probabilities u and v, the joint probability z
satisfies the Fréchet–Hoeffding inequalities. If either marginal is 0
or 1, the bounds pin down z without using the dependence parameter.
This file takes the four inequalities as hypotheses and proves both
the boundary values and failure of identification.
-/

universe u v

variable {K : Type u} [LE K] [Zero K] [OfNat K 1] [Add K] [Sub K]

/-- The componentwise form of max(0,u+v−1) ≤ z ≤ min(u,v). -/
structure BoundsAt (u v z : K) : Prop where
  nonneg : 0 ≤ z
  lower : u + v - 1 ≤ z
  left : z ≤ u
  right : z ≤ v

/-- These suffice from the ordered additive structure of the real line. -/
structure ScalarLaws (K : Type u) [LE K] [OfNat K 1] [Add K] [Sub K] : Prop where
  antisymm : ∀ x y : K, x ≤ y → y ≤ x → x = y
  one_add_sub : ∀ x : K, 1 + x - 1 = x
  add_one_sub : ∀ x : K, x + 1 - 1 = x

/-- The four edge values of every joint CDF satisfying the bounds. -/
theorem edgeValues (laws : ScalarLaws K) {u v z : K} (b : BoundsAt u v z) :
    (u = 0 → z = 0) ∧ (v = 0 → z = 0) ∧
    (u = 1 → z = v) ∧ (v = 1 → z = u) := by
  constructor
  · intro hu
    exact laws.antisymm z 0 (hu ▸ b.left) b.nonneg
  constructor
  · intro hv
    exact laws.antisymm z 0 (hv ▸ b.right) b.nonneg
  constructor
  · intro hu
    apply laws.antisymm z v b.right
    simpa only [hu, laws.one_add_sub] using b.lower
  · intro hv
    apply laws.antisymm z u b.left
    simpa only [hv, laws.add_one_sub] using b.lower

/-- Two allowable parameters yield exactly the same joint probability
at any boundary pair of marginals. The parameter type may, for instance,
be the interval of allowable correlations. -/
theorem sameAtEdge (laws : ScalarLaws K) {R : Type v} (C : R → K → K → K)
    {u v : K} (edge : u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1)
    {r s : R} (br : BoundsAt u v (C r u v)) (bs : BoundsAt u v (C s u v)) :
    C r u v = C s u v := by
  obtain ⟨r0, r0', r1, r1'⟩ := edgeValues laws br
  obtain ⟨s0, s0', s1, s1'⟩ := edgeValues laws bs
  rcases edge with h | h | h | h
  · exact (r0 h).trans (s0 h).symm
  · exact (r0' h).trans (s0' h).symm
  · exact (r1 h).trans (s1 h).symm
  · exact (r1' h).trans (s1' h).symm

/-- If the parameter space contains distinct r and s, observing this
joint probability at an edge does not identify the parameter. -/
theorem notIdentifiedAtEdge (laws : ScalarLaws K) {R : Type v} (C : R → K → K → K)
    {u v : K} (edge : u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1)
    {r s : R} (different : r ≠ s)
    (br : BoundsAt u v (C r u v)) (bs : BoundsAt u v (C s u v)) :
    ¬ (∀ i j : R, C i u v = C j u v → i = j) := by
  intro identified
  exact different (identified r s (sameAtEdge laws C edge br bs))

/-- If the outcome marginal is 0 or 1, every instrument value gives the
same joint probability for r and s. Observing both moment equations
(or any number of instruments) does not restore point identification. -/
theorem notIdentifiedAcrossInstruments
    (laws : ScalarLaws K) {R : Type v} {Z : Type} (C : R → K → K → K)
    {u : K} (edge : u = 0 ∨ u = 1) (propensity : Z → K)
    {r s : R} (different : r ≠ s)
    (br : ∀ z, BoundsAt u (propensity z) (C r u (propensity z)))
    (bs : ∀ z, BoundsAt u (propensity z) (C s u (propensity z))) :
    ¬ (∀ i j : R, (∀ z, C i u (propensity z) = C j u (propensity z)) → i = j) := by
  intro identified
  apply different
  apply identified r s
  intro z
  apply sameAtEdge laws C _ (br z) (bs z)
  rcases edge with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))

end DRSelection.Endpoint
