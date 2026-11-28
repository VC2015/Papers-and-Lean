import ExtremalQR.CompactCoefficients
open Filter Set
open scoped Topology
namespace ExtremalQR.RegressionTails
open Classification Inversion Tails TailQuantiles
noncomputable section

variable {X U : Type*} [TopologicalSpace U] [CompactSpace U] {d : ℕ} {row : X → Fin d → ℝ}
    {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ} {K : X → ℝ} {μ : X} {b : ℝ → Fin d → ℝ}
    (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (i₀ : Fin d) (intercept : ∀ x, row x i₀ = 1)
    (s m : U → ℝ) (cs : Continuous s) (cm : Continuous m) (hs : ∀ u, 0 < s u)
    (hm : ∀ u, 0 < m u) (ne : ∀ u, m u ≠ 1)

/-- R1 evaluates the conditional generalized inverse at the centered mean
design. Since this design is the intercept basis vector, the reference
quantile equals the intercept coefficient (relative to the reference line). -/
theorem reference_intercept (mean : row μ = Pi.single i₀ 1) (reference : G μ = F)
    (linear : ∀ᶠ p in 𝓝[>] (0:ℝ), sInf {y | p < G μ y} = designMap row (b p) μ) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), b p i₀ = sInf {y | p < F y} := by
  filter_upwards [linear] with p h
  simpa [designMap,mean,Pi.single_apply,ite_mul,reference] using h.symm

/-- Joint uniform limits in (9.5)–(9.7), expressed in the coordinates of
the paper. The same coefficient c enters all three conclusions. -/
def CoordinateLimits (row : X → Fin d → ℝ) (μ : X) (b : ℝ → Fin d → ℝ) (i₀ : Fin d)
    (s m a : U → ℝ) (c v : Fin d → ℝ) : Prop :=
  let p := fun z u => s u*z
  let gap := fun z u => b (m u*p z u)-b (p z u)
  ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u,
    (∀ j, j ≠ i₀ → dist (c j / a u) (b (p z u) j / designMap row (gap z u) μ) < ε) ∧
    (∀ x, dist ((designMap row c x-designMap row c μ)/a u)
      ((designMap row (b (p z u)) x-designMap row (b (p z u)) μ)/designMap row (gap z u) μ) < ε) ∧
    (∀ x, dist (designMap row v x) (designMap row (gap z u) x/designMap row (gap z u) μ) < ε)

include model rank B bound intercept cs cm hs hm ne in
private theorem coordinates_of_shape (D : Domain e F) (reference : G μ = F) (a : U → ℝ)
    (ca : Continuous a) (na : ∀ u, a u ≠ 0) (c v : Fin d → ℝ)
    (center : ∀ u x, (designMap row c x-designMap row c μ)/a u =
      (D.shape (-Real.log (K x))-D.shape 0)/(D.shape (Real.log (m u))-D.shape 0))
    (gap : ∀ u x, designMap row v x =
      (D.shape (Real.log (m u)-Real.log (K x))-D.shape (-Real.log (K x)))/
        (D.shape (Real.log (m u))-D.shape 0)) : CoordinateLimits row μ b i₀ s m a c v := by
  let one : Fin d → ℝ := Pi.single i₀ 1
  have ho (x : X) : designMap row one x = 1 := by simp [one,designMap,Pi.single_apply,mul_ite,intercept]
  let Q := fun p => designMap row (b p) μ
  have hQ : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut F p (Q p) := by simpa [Q,reference] using model.linearQuantile μ
  let w := fun u => (a u)⁻¹ • (c-designMap row c μ • one)
  have cw : Continuous w := (ca.inv₀ na).smul continuous_const
  have hw (u : U) (x : X) : designMap row (w u) x = (designMap row c x-designMap row c μ)/a u := by
    simp [w,ho,div_eq_inv_mul]
  obtain ⟨coef,dev⟩ := compact_centered_coefficients D model rank B bound one ho hQ s m cs cm hs hm ne
    w cw (fun u x => (hw u x).trans (center u x))
  have gaps := compact_design_spacings D model rank B bound hQ s m cs cm hs hm ne v gap
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp coef ε he,dev ε he,gaps ε he] with z h1 h2 h3 u
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have h := (dist_le_pi_dist _ _ j).trans_lt (h1 u)
    simpa [w,one,Pi.single_apply,Ne.symm hj,hj,Q,div_eq_inv_mul] using h
  · intro x
    simpa [hw,Q] using h2 u x
  · intro x
    simpa [Q] using h3 u x

include model rank B bound intercept cs cm hs hm ne in
theorem gumbel_coordinate_limits (reference : G μ = F) (aux : ℝ → ℝ) (pos : ∀ᶠ z in e.filter, 0 < aux z)
    (domain : ∀ t : ℝ, Tendsto (fun z => F (z+aux z*t)/F z) e.filter (𝓝 (Real.exp t))) :
    ∃ c, designMap row c μ = 0 ∧ (∀ x, K x = Real.exp (-(designMap row c x))) ∧
      CoordinateLimits row μ b i₀ s m (fun u => Real.log (m u)) c (Pi.single i₀ 1) := by
  let one : Fin d → ℝ := Pi.single i₀ 1
  have ho (x : X) : designMap row one x = 1 := by simp [one,designMap,Pi.single_apply,mul_ite,intercept]
  obtain ⟨c,avg,tail⟩ := theorem3_1_gumbel model one ho aux pos domain
  have hn u := Real.log_ne_zero_of_pos_of_ne_one (hm u) (ne u)
  refine ⟨c,avg,tail,coordinates_of_shape model rank B bound i₀ intercept s m cs cm hs hm ne
    (Domain.gumbel aux pos domain) reference _ (cm.log (fun u => (hm u).ne')) hn c one ?_ ?_⟩
  · intro u x
    simp [Domain.gumbel,avg,tail]
  · intro u x
    simp [Domain.gumbel,ho,hn]

include model rank B bound intercept cs cm hs hm ne in
theorem power_coordinate_limits (reference : G μ = F) (ξ t : ℝ)
    (types : (t = 1 ∧ ξ < 0) ∨ (t = -1 ∧ 0 < ξ)) (sign : ∀ᶠ z in e.filter, 0 < t*z)
    (domain : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v*z)/F z) e.filter (𝓝 (v ^ (-1/ξ)))) :
    ∃ c, designMap row c μ = 1 ∧ (∀ x, 0 < designMap row c x ∧ K x = (designMap row c x)^(1/ξ)) ∧
      CoordinateLimits row μ b i₀ s m (fun u => (m u)^(-ξ)-1) c c := by
  have hξ : ξ ≠ 0 := by rcases types with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
  have ht : t ≠ 0 := by rcases types with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  obtain ⟨c,avg,tail⟩ := theorem3_1_power model ξ hξ domain
  let D := Domain.power ξ t types sign domain
  have val (k : ℝ) (hk : 0 < k) (x : X) : D.shape (Real.log k-Real.log (K x)) =
      t*k^(-ξ)*designMap row c x := by
    simpa [D,Domain.power] using (Extreme.population_eta_power (designMap row) c ξ t k hξ hk K
      (fun y => (tail y).1) (fun y => (tail y).2) x).symm
  have base (x : X) : D.shape (-Real.log (K x)) = t*designMap row c x := by simpa using val 1 one_pos x
  have ref (u : U) : D.shape (Real.log (m u)) = t*(m u)^(-ξ) := by simpa [model.anchor,avg] using val (m u) (hm u) μ
  have zero : D.shape 0 = t := by simp [D,Domain.power]
  have hn (u : U) : (m u)^(-ξ)-1 ≠ 0 := by
    intro h
    have eq := D.mono.injective.ne (Real.log_ne_zero_of_pos_of_ne_one (hm u) (ne u))
    apply eq
    rw [ref,zero,sub_eq_zero.mp h,mul_one]
  refine ⟨c,avg,tail,coordinates_of_shape model rank B bound i₀ intercept s m cs cm hs hm ne D
    reference _ ((cm.rpow_const (fun u => Or.inl (hm u).ne')).sub continuous_const) hn c c ?_ ?_⟩
  · intro u x
    rw [avg,base,ref,zero,← mul_sub_one,← mul_sub_one,mul_div_mul_left _ _ ht]
  · intro u x
    rw [val _ (hm u),base,ref,zero]
    have h := mul_ne_zero ht (hn u)
    apply (eq_div_iff (by simpa [mul_sub] using h)).mpr
    ring
end
end ExtremalQR.RegressionTails
