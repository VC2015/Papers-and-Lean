import ExtremalQR.CompactCoefficients
open Filter Set
open scoped Topology
namespace ExtremalQR.RegressionTails
open Classification Inversion Tails TailQuantiles
noncomputable section
variable {U X : Type*} [TopologicalSpace U] [CompactSpace U]

/-- A single right-neighborhood of zero works for every level τ=sτ′
when s ranges over a compact subset of the positive half-line. -/
theorem compact_levels_eventually (s : U → ℝ) (cs : Continuous s) (hs : ∀ u, 0 < s u)
    {P : ℝ → Prop} (h : ∀ᶠ p in 𝓝[>] (0:ℝ), P p) : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u, P (s u*z) := by
  obtain ⟨δ,hδ,good⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  obtain ⟨C,hC⟩ := (isCompact_range cs).bddAbove
  let B := max C 1
  have pos : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  apply mem_nhdsGT_iff_exists_Ioc_subset.mpr
  refine ⟨δ/B,div_pos hδ pos,?_⟩
  intro z hz u
  apply good
  refine ⟨mul_pos (hs u) hz.1,?_⟩
  have ub : s u ≤ B := (hC (mem_range_self u)).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right ub hz.1.le).trans (by rw [mul_comm]; exact (le_div_iff₀ pos).mp hz.2)

variable {d : ℕ} {row : X → Fin d → ℝ} {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ}
    {K : X → ℝ} {μ : X} {b : ℝ → Fin d → ℝ}
    (model : Model (designMap row) e F G K μ b) (rank : Function.Injective (designMap row))
    (B : ℝ) (bound : ∀ x j, |row x j| ≤ B) (one : Fin d → ℝ) (intercept : ∀ x, designMap row one x = 1)
    (s : U → ℝ) (cs : Continuous s) (hs : ∀ u, 0 < s u)
include model rank cs hs in
/-- The full coefficient vector divided by the reference quantile tends to
the classified c in either power domain, uniformly over the levels in (9.3). -/
theorem power_reference_coefficients (reference : G μ = F) (ξ t : ℝ)
    (types : (t = 1 ∧ ξ < 0) ∨ (t = -1 ∧ 0 < ξ)) (sign : ∀ᶠ z in e.filter, 0 < t*z)
    (domain : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z)/F z) e.filter (𝓝 (v ^ (-1/ξ))))
    (c : Fin d → ℝ) (classif : ∀ x, 0 < designMap row c x ∧ K x = (designMap row c x)^(1/ξ)) :
    TendstoUniformly (fun z u => (designMap row (b (s u*z)) μ)⁻¹ • b (s u*z)) (fun _ => c)
      (𝓝[>] (0:ℝ)) := by
  let D := Domain.power ξ t types sign domain
  let Q := fun p => designMap row (b p) μ
  have hQ : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut F p (Q p) := by simpa [reference,Q] using model.linearQuantile μ
  have hξ : ξ ≠ 0 := by rcases types with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
  have tt : t*t = 1 := by rcases types with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  let Xr := designMap row
  have fit (x : X) : Tendsto (fun p => Xr ((Q p)⁻¹ • b p) x) (𝓝[>] (0:ℝ)) (𝓝 (Xr c x)) := by
    have h := regressionQuantile D model (p := id) tendsto_id (tendsto_const_nhds (x := (1:ℝ))) one_pos hQ x
    have val := Extreme.population_eta_power Xr c ξ t 1 hξ one_pos K (fun y => (classif y).1) (fun y => (classif y).2) x
    have hv : D.shape (Real.log 1-Real.log (K x)) = t*Xr c x := by simpa [D,Domain.power] using val.symm
    rw [hv] at h
    have lim := h.const_mul t
    rw [← mul_assoc,tt,one_mul] at lim
    apply lim.congr'
    filter_upwards [(D.atQuantile model.reference (p := id) tendsto_id hQ).scale_pos] with p hp
    change 0 < t * Q p at hp
    have ht : t ≠ 0 := left_ne_zero_of_mul hp.ne'
    have hq : Q p ≠ 0 := right_ne_zero_of_mul hp.ne'
    simp [Xr,D,Domain.power,div_eq_mul_inv,ht,hq,mul_comm,mul_left_comm,mul_assoc]
  obtain ⟨c',hc,lim⟩ := coefficientLimit Xr rank (𝓝[>] (0:ℝ)) _ _ fit
  have eq : c' = c := rank (funext hc)
  rw [eq] at lim
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  apply compact_levels_eventually s cs hs (P := fun p => dist c ((Q p)⁻¹ • b p) < ε)
  exact (Metric.tendsto_nhds.mp lim ε he).mono fun p h => (dist_comm _ _).trans_lt h

include model rank B bound intercept cs hs in
/-- Equation (9.8) with arbitrary compactly indexed choices of all three
multipliers and the entire covariate support. -/
theorem compact_three_multiplier_ratios [TopologicalSpace X] [CompactSpace X] (D : Domain e F)
    (shift : SpacingShift D.shape) (hrow : Continuous row) (reference : G μ = F) (l m : U → ℝ)
    (cl : Continuous l) (cm : Continuous m) (hl : ∀ u, 0 < l u) (hm : ∀ u, 0 < m u)
    (ne : ∀ u, m u ≠ 1) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u x,
      dist ((D.shape (Real.log (l u))-D.shape 0)/(D.shape (Real.log (m u))-D.shape 0))
        (designMap row (b (l u*(s u*z))-b (s u*z)) x/designMap row (b (m u*(s u*z))-b (s u*z)) x) < ε := by
  intro ε he
  have hQ := model.linearQuantile μ
  rw [reference] at hQ
  have h := compactSpacingRatios D shift model rank hrow B bound one intercept hQ cl cm hl hm ne ε he
  filter_upwards [compact_levels_eventually s cs hs h] with z hz u x using hz u u x
end
end ExtremalQR.RegressionTails
