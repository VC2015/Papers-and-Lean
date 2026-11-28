import ExtremalQR.Inversion
import ExtremalQR.Tails

/-! # Theorem 3.1 from the CDF tail assumptions

The finite lower endpoint in R1 is zero. The other possibility is an unbounded
lower tail. In either case, a positive CDF value tending to zero forces its
argument toward the endpoint. This observation allows R1 to be used at all the
test points appearing in (3.1).
-/

open Filter Set
open scoped Topology
namespace ExtremalQR.Classification
open ExtremalQR.Inversion ExtremalQR.Tails

inductive Endpoint | zero | negInf

def Endpoint.filter : Endpoint → Filter ℝ
  | .zero => 𝓝[>] (0 : ℝ)
  | .negInf => atBot

def Endpoint.above : Endpoint → ℝ → Prop
  | .zero, y => 0 < y
  | .negInf, _ => True

instance (e : Endpoint) : e.filter.NeBot := by cases e <;> dsimp [Endpoint.filter] <;> infer_instance

/-- These are the reference CDF properties at its lower endpoint. -/
structure Reference (e : Endpoint) (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  positive : ∀ y, 0 < F y ↔ e.above y
  vanishes : Tendsto F e.filter (𝓝 0)

theorem Reference.small {e F} (r : Reference e F) : Tendsto F e.filter (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨r.vanishes, ?_⟩
  cases e with
  | negInf => exact Eventually.of_forall (fun y => (r.positive y).2 trivial)
  | zero =>
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with y hy
    exact (r.positive y).2 hy

/-- A test point with vanishing positive CDF must approach the declared endpoint. -/
theorem Reference.locate {e F} (r : Reference e F) {A : Type*} {L : Filter A} {w : A → ℝ}
    (hw : Tendsto (fun t => F (w t)) L (𝓝[>] (0 : ℝ))) : Tendsto w L e.filter := by
  obtain ⟨hzero, hpos⟩ := tendsto_nhdsWithin_iff.mp hw
  have smaller (b : ℝ) (hb : e.above b) : ∀ᶠ t in L, w t < b := by
    filter_upwards [hzero.eventually_lt_const ((r.positive b).mpr hb)] with t ht
    exact lt_of_not_ge (fun h => (not_le_of_gt ht) (r.mono h))
  cases e with
  | negInf => exact tendsto_atBot.mpr (fun b => (smaller b trivial).mono fun _ h => h.le)
  | zero =>
    have hwp : ∀ᶠ t in L, 0 < w t := hpos.mono fun t h => (r.positive _).1 h
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, hwp⟩
    · intro b hb
      exact hwp.mono fun _ h => hb.trans h
    · exact fun b hb => smaller b hb

theorem Reference.test {e F} (r : Reference e F) {w : ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (hw : Tendsto (fun z => F (w z) / F z) e.filter (𝓝 v)) :
    Tendsto w e.filter e.filter := by
  have hp := (tendsto_nhdsWithin_iff.mp r.small).2
  have he : (fun z => F (w z) / F z * F z) =ᶠ[e.filter] (fun z => F (w z)) := by
    filter_upwards [hp] with z hz using div_mul_cancel₀ _ (ne_of_gt hz)
  have hzero := (hw.mul r.vanishes).congr' he
  apply r.locate (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hzero, ?_⟩)
  filter_upwards [hp, hw.eventually_const_lt hv] with z hpz hz
  exact (div_pos_iff_of_pos_right hpz).mp hz

/-- R1 supplies the pointwise CDF comparison. Linearity of the conditional residual
quantile is expressed by its two cut inequalities at every sufficiently small level.
Here `b p` is the paper's `β(p) - βr`. -/
structure Model {V X : Type*} [AddCommGroup V] [Module ℝ V] (D : V →ₗ[ℝ] (X → ℝ))
    (e : Endpoint) (F : ℝ → ℝ) (G : X → ℝ → ℝ) (K : X → ℝ) (μ : X) (b : ℝ → V) : Prop where
  reference : Reference e F
  positive : ∀ x, 0 < K x
  anchor : K μ = 1
  equivalence : ∀ x, Tendsto (fun y => G x y / F y) e.filter (𝓝 (K x))
  linearQuantile : ∀ x, ∀ᶠ p in 𝓝[>] (0 : ℝ), QuantileCut (G x) p (D (b p) x)

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {D : V →ₗ[ℝ] (X → ℝ)} {e : Endpoint} {F : ℝ → ℝ} {G : X → ℝ → ℝ}
variable {K : X → ℝ} {μ : X} {b : ℝ → V}

omit [FiniteDimensional ℝ V] in
/-- Form the model from ordinary CDFs and the generalized inverse in (2.1).
Only the residual coefficient vector enters after subtraction of the reference line. -/
theorem modelOfLinearQuantiles (r : Reference e F) (hK : ∀ x, 0 < K x) (hμ : K μ = 1)
    (equiv : ∀ x, Tendsto (fun y => G x y / F y) e.filter (𝓝 (K x)))
    (mono : ∀ x, Monotone (G x)) (left : ∀ x, Tendsto (G x) atBot (𝓝 0))
    (right : ∀ x, Tendsto (G x) atTop (𝓝 1))
    (linear : ∀ x, ∀ᶠ p in 𝓝[>] (0 : ℝ), sInf {y | p < G x y} = D (b p) x) :
    Model D e F G K μ b := by
  refine ⟨r, hK, hμ, equiv, ?_⟩
  intro x
  have ltOne : ∀ᶠ p in 𝓝[>] (0 : ℝ), p < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [linear x, ltOne, (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)]
    with p hq hup hpos
  rw [← hq]
  obtain ⟨b₀, hb⟩ := ((left x).eventually_lt_const hpos).exists
  obtain ⟨a₀, ha⟩ := ((right x).eventually_const_lt hup).exists
  exact quantileCut_sInf (mono x) p ⟨a₀, ha⟩
    ⟨b₀, fun y hy => le_of_not_gt (fun h => (not_le_of_gt hy) ((mono x h.le).trans hb.le))⟩

/-- Theorem 3.1, type 1. The constant regression function is represented by the intercept. -/
theorem theorem3_1_gumbel (model : Model D e F G K μ b) (one : V) (intercept : ∀ x, D one x = 1)
    (a : ℝ → ℝ) (ha : ∀ᶠ z in e.filter, 0 < a z)
    (domain : ∀ s : ℝ, Tendsto (fun z => F (z + a z * s) / F z) e.filter (𝓝 (Real.exp s))) :
    ∃ c : V, D c μ = 0 ∧ ∀ x, K x = Real.exp (-(D c x)) := by
  apply gumbelClassification D μ K model.positive model.anchor e.filter
    (fun z => (a z)⁻¹ • (b (F z) - z • one))
  intro x
  have h := gumbelQuantile (z := id) (q := fun p => D (b p) x) (model.positive x)
    (tendsto_nhdsWithin_iff.mp model.reference.small).2 ha
    (model.reference.small.eventually (model.linearQuantile x)) domain
    (fun s => (model.equivalence x).comp (model.reference.test (Real.exp_pos _) (domain s)))
  simpa [id, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, intercept,
    div_eq_inv_mul] using h

/-- Theorem 3.1, types 2 and 3. A sign makes the reference threshold a positive scale.
It is minus one at the infinite endpoint and plus one at the finite endpoint. -/
theorem theorem3_1_power (model : Model D e F G K μ b) (ξ : ℝ) (hξ : ξ ≠ 0)
    (domain : ∀ v : ℝ, 0 < v → Tendsto (fun z => F (v * z) / F z) e.filter (𝓝 (v ^ (-1 / ξ)))) :
    ∃ c : V, D c μ = 1 ∧ ∀ x, 0 < D c x ∧ K x = (D c x) ^ (1 / ξ) := by
  obtain ⟨d, hd, hs⟩ : ∃ d : ℝ, d * d = 1 ∧ ∀ᶠ z in e.filter, 0 < d * z := by
    cases e with
    | zero =>
      exact ⟨1, by norm_num, by simpa [Endpoint.filter] using
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)⟩
    | negInf =>
      exact ⟨-1, by norm_num, by simpa [Endpoint.filter] using
        (eventually_lt_atBot (0 : ℝ))⟩
  apply powerClassification D μ K ξ hξ model.positive model.anchor e.filter
    (fun z => z⁻¹ • b (F z))
  intro x
  have h := powerQuantile (z := id) (q := fun p => D (b p) x) (model.positive x) hξ hd
    (tendsto_nhdsWithin_iff.mp model.reference.small).2 hs
    (model.reference.small.eventually (model.linearQuantile x)) domain
    (fun v hv => (model.equivalence x).comp
      (model.reference.test (Real.rpow_pos_of_pos hv _) (domain v hv)))
  simpa [id, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using h

end ExtremalQR.Classification
