import ExtremalQR.CompactSpacings
import ExtremalQR.TheoremFourOne
open Filter Set
open scoped Topology
namespace ExtremalQR.RegressionTails
open Classification Inversion Tails TailQuantiles
noncomputable section

theorem uniform_of_moving {U E : Type*} [TopologicalSpace U] [CompactSpace U] [PseudoMetricSpace E]
    (f : ℝ → U → E) (c : U → E) (hc : Continuous c)
    (lim : ∀ u : U, Tendsto (fun z : ℝ × U => f z.1 z.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝 (c u))) :
    TendstoUniformly f c (𝓝[>] (0:ℝ)) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  let good : Set (ℝ × U) := {z | dist (c z.2) (f z.1 z.2) < ε}
  have loc (u : U) : good ∈ (𝓝[>] (0:ℝ)) ×ˢ 𝓝 u := by
    have h := (hc.continuousAt.tendsto.comp tendsto_snd).dist (lim u)
    rw [dist_self] at h
    exact h.eventually_lt_const he
  have h := (isCompact_univ : IsCompact (univ : Set U)).mem_prod_nhdsSet_of_forall (s := good) (fun u _ => loc u)
  rw [nhdsSet_univ] at h
  obtain ⟨a,ha,cond⟩ := mem_prod_iff_left.mp h
  have h' : ∀ u, ∀ p ∈ a, (p,u) ∈ good := by simpa using cond
  filter_upwards [ha] with p hp u using h' u p hp

variable {X U : Type*} [TopologicalSpace U] [CompactSpace U] {d : ℕ} {row : X → Fin d → ℝ}
    {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ} {K : X → ℝ} {μ : X} {b : ℝ → Fin d → ℝ}
    {Q : ℝ → ℝ} (D : Domain e F) (model : Model (designMap row) e F G K μ b)
    (rank : Function.Injective (designMap row)) (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (one : Fin d → ℝ) (intercept : ∀ x, designMap row one x = 1)
    (hQ : ∀ᶠ p in 𝓝[>] (0:ℝ), QuantileCut F p (Q p))
    (s m : U → ℝ) (cs : Continuous s) (cm : Continuous m) (hs : ∀ u, 0 < s u)
    (hm : ∀ u, 0 < m u) (ne : ∀ u, m u ≠ 1)

omit [CompactSpace U] in
include cs hs in
theorem moving_base (u : U) : Tendsto (fun z : ℝ × U => s z.2*z.1)
    ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝[>] (0:ℝ)) := by
  have up : Tendsto (fun z : ℝ × U => s z.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝 (s u)) :=
    cs.continuousAt.tendsto.comp tendsto_snd
  have p : Tendsto (fun z : ℝ × U => z.1) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝[>] (0:ℝ)) := tendsto_fst
  obtain ⟨hz,hp⟩ := tendsto_nhdsWithin_iff.mp p
  exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using up.mul hz,
    ((up.eventually_const_lt (hs u)).and hp).mono fun _ h => mul_pos h.1 h.2⟩

include model rank B bound intercept hQ cs cm hs hm ne in
/-- The vector of nonintercept coefficients, after removing the reference
quantile, converges uniformly for τ=sτ′ and spacing multiplier m on a
compact parameter set. The fitted deviations converge uniformly over x. -/
theorem compact_centered_coefficients (v : U → Fin d → ℝ) (cv : Continuous v)
    (form : ∀ u x, designMap row (v u) x =
      (D.shape (-Real.log (K x))-D.shape 0)/(D.shape (Real.log (m u))-D.shape 0)) :
    let p := fun z u => s u*z
    let Δ := fun z u => Q (m u*p z u)-Q (p z u)
    let g := fun z u => (Δ z u)⁻¹ • (b (p z u)-Q (p z u) • one)
    TendstoUniformly g v (𝓝[>] (0:ℝ)) ∧
      ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u x,
        dist (designMap row (v u) x) ((designMap row (b (p z u)) x-Q (p z u))/Δ z u) < ε := by
  intro p Δ g
  have mov (u : U) := centeredSlopes D model rank B bound one intercept (moving_base s cs hs u)
    (cm.continuousAt.tendsto.comp tendsto_snd) (hm u) (ne u) hQ
  have lim (u : U) : Tendsto (fun z : ℝ × U => g z.1 z.2) ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 u) (𝓝 (v u)) := by
    obtain ⟨c,hc,conv,_⟩ := mov u
    have eq := rank (show designMap row c = designMap row (v u) from funext fun x => (hc x).trans (form u x).symm)
    exact eq ▸ conv
  refine ⟨uniform_of_moving g v cv lim,?_⟩
  let err := fun z u => ∑ i, B*|v u i-g z u i|
  have cv' : TendstoUniformly err (fun _ => (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply uniform_of_moving _ _ continuous_const
    intro u
    have diff := (cv.continuousAt.tendsto.comp tendsto_snd).sub (lim u)
    rw [sub_self] at diff
    simpa only [err,Pi.sub_apply,Pi.zero_apply,abs_zero,mul_zero,Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun i _ => ((tendsto_pi_nhds.mp diff i).abs.const_mul B))
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp cv' ε he] with z hz u x
  have ed := hz u
  have id : designMap row (g z u) x = (designMap row (b (p z u)) x-Q (p z u))/Δ z u := by
    simp [g,map_smul,intercept,div_eq_inv_mul]
  rw [← id,Real.dist_eq,show designMap row (v u) x-designMap row (g z u) x = ∑ i, row x i*(v u i-g z u i) by
    simp [designMap,mul_sub,Finset.sum_sub_distrib]]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
  apply (Finset.sum_le_sum (g := fun i => B*|v u i-g z u i|) (fun i _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bound x i) (abs_nonneg _))).trans_lt
  exact (le_abs_self (err z u)).trans_lt (by simpa [Real.dist_eq] using ed)

include model rank B bound hQ cs cm hs hm ne in
/-- Uniformity of the design spacing in (9.7) over both compact level
multipliers, allowing the covariate to range over the whole support. -/
theorem compact_design_spacings (v : Fin d → ℝ)
    (form : ∀ u x, designMap row v x =
      (D.shape (Real.log (m u)-Real.log (K x))-D.shape (-Real.log (K x)))/
        (D.shape (Real.log (m u))-D.shape 0)) :
    ∀ ε > 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ u x, dist (designMap row v x)
      (designMap row (b (m u*(s u*z))-b (s u*z)) x/(Q (m u*(s u*z))-Q (s u*z))) < ε := by
  intro ε he
  let good : Set (ℝ × U) := {z | ∀ x, dist (designMap row v x)
    (designMap row (b (m z.2*(s z.2*z.1))-b (s z.2*z.1)) x/(Q (m z.2*(s z.2*z.1))-Q (s z.2*z.1))) < ε}
  have loc (u : U) : good ∈ (𝓝[>] (0:ℝ)) ×ˢ 𝓝 u := by
    have h := uniformSpacings D model rank B bound (moving_base s cs hs u)
      (cm.continuousAt.tendsto.comp tendsto_snd) (hm u) (ne u) hQ
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε he] with z hz x
    exact (form u x) ▸ hz x
  have h := (isCompact_univ : IsCompact (univ : Set U)).mem_prod_nhdsSet_of_forall (s := good) (fun u _ => loc u)
  rw [nhdsSet_univ] at h
  obtain ⟨a,ha,cond⟩ := mem_prod_iff_left.mp h
  have h' : ∀ u, ∀ p ∈ a, (p,u) ∈ good := by simpa using cond
  filter_upwards [ha] with z hz u using h' u z hz
end
end ExtremalQR.RegressionTails
