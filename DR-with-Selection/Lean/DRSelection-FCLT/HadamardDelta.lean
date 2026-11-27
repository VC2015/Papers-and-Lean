import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-! Deterministic tangential linearization for the two functional delta-method
corollaries. The derivative takes directions in the ambient normed space, as
in the paper's extension hypothesis. The approximating directions need only
give admissible parameter values, and their limits must be tangent. -/

open Filter Set
open scoped Topology
noncomputable section
namespace DRSelection.HadamardDelta

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite differences along a rescaled perturbation at the population parameter. -/
noncomputable def change (f : E → F) (x : E) (t : ℝ) (v : E) : F := t⁻¹ • (f (x+t • v) - f x)

/-- Sequential definition of a Hadamard derivative at a point of the domain,
tangentially to T, with a continuous linear extension L to the ambient space. -/
noncomputable def HasTangentialDeriv (f : E → F) (D T : Set E) (x : E) (L : E →L[ℝ] F) : Prop :=
  x ∈ D ∧ ∀ (t : ℕ → ℝ) (v : ℕ → E) (h : E), h ∈ T →
    Tendsto t atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < t n) →
    Tendsto v atTop (𝓝 h) → (∀ᶠ n in atTop, x + t n • v n ∈ D) →
    Tendsto (fun n => change f x (t n) (v n)) atTop (𝓝 (L h))

variable {f : E → F} {D T : Set E} {x : E} {L : E →L[ℝ] F}
variable {t : ℕ → ℝ} {a b : ℕ → E} {u v : E}

/-- Subtracting the linear term at the observed direction gives a vanishing remainder. -/
theorem remainder (hF : HasTangentialDeriv f D T x L) (hu : u ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (ha : Tendsto a atTop (𝓝 u)) (hD : ∀ᶠ n in atTop, x + t n • a n ∈ D) :
    Tendsto (fun n => change f x (t n) (a n) - L (a n)) atTop (𝓝 0) := by
  simpa using (hF.2 t a u hu ht hp ha hD).sub (L.continuous.continuousAt.tendsto.comp ha)

/-- Centering the increment at a perturbed base is exactly the difference of
the two remainders centered at the population parameter. -/
theorem moving_remainder_eq (f : E → F) (L : E →L[ℝ] F) (x : E) (s : ℝ) (w z : E) :
    change f (x+s • w) s z - L z =
    (change f x s (w+z) - L (w+z)) - (change f x s w - L w) := by
  simp only [change,smul_add,add_assoc,map_add,smul_sub]
  abel

/-- When the rescaled base direction aₙ converges to u and the increment bₙ
converges to v, expand about x twice. Only u and u+v must be tangent, and both
parameter paths must eventually lie in D. -/
theorem bootstrap_remainder (hF : HasTangentialDeriv f D T x L) (hu : u ∈ T) (huv : u+v ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hD : ∀ᶠ n in atTop, x + t n • a n ∈ D)
    (hDb : ∀ᶠ n in atTop, (x + t n • a n) + t n • b n ∈ D) :
    Tendsto (fun n => change f (x+t n • a n) (t n) (b n) - L (b n)) atTop (𝓝 0) := by
  have hsum := remainder hF huv ht hp (ha.add hb) (by simpa [smul_add,add_assoc] using hDb)
  have hbase := remainder hF hu ht hp ha hD
  have h := hsum.sub hbase
  rw [sub_zero] at h
  exact h.congr fun n => (moving_remainder_eq f L x (t n) (a n) (b n)).symm

/-- The same expansion yields the derivative at the limiting bootstrap increment. -/
theorem bootstrap_limit (hF : HasTangentialDeriv f D T x L) (hu : u ∈ T) (huv : u+v ∈ T)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < t n)
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hD : ∀ᶠ n in atTop, x + t n • a n ∈ D)
    (hDb : ∀ᶠ n in atTop, (x + t n • a n) + t n • b n ∈ D) :
    Tendsto (fun n => change f (x+t n • a n) (t n) (b n)) atTop (𝓝 (L v)) := by
  simpa using (bootstrap_remainder hF hu huv ht hp ha hb hD hDb).add
    (L.continuous.continuousAt.tendsto.comp hb)

/-- Tightness controls random directions by neighborhoods of compact sets of
tangent directions. The linearization is uniform over all admissible directions
in one such neighborhood, even when the directions themselves are outside T. -/
theorem uniform_near_compact (hF : HasTangentialDeriv f D T x L) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : ℝ) (w : E), 0 < s → s < δ → x+s • w ∈ D →
      (∃ k ∈ K, dist k w < δ) → ‖change f x s w - L w‖ < ε := by
  by_contra! h
  let scale := fun n : ℕ => 1 / ((n : ℝ)+1)
  have hs (n : ℕ) : 0 < scale n := by dsimp [scale]; positivity
  have hs0 : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s w spos ssmall hD hnear hbad using fun n => h (scale n) (hs n)
  choose k hk hkw using hnear
  obtain ⟨z,hz,j,hj,hkj⟩ := hK.tendsto_subseq hk
  have hdist : Tendsto (fun n => dist (k n) (w n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hkw n).le) hs0
  have hwj := hkj.congr_dist (hdist.comp hj.tendsto_atTop)
  have hsall : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun n => (spos n).le) (fun n => (ssmall n).le) hs0
  have hrem := remainder hF (hKT hz) (hsall.comp hj.tendsto_atTop)
    (.of_forall fun n => spos (j n)) hwj (.of_forall fun n => hD (j n))
  obtain ⟨n,hn⟩ := (hrem.norm.eventually_lt_const (by simpa using hε)).exists
  exact (not_lt_of_ge (hbad (j n))) hn

/-- The two perturbed directions can be controlled by the same compact set of
tangent directions. Compact sets for the two paths can be combined by union. -/
theorem bootstrap_uniform_near_compact (hF : HasTangentialDeriv f D T x L) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : ℝ) (w z : E), 0 < s → s < δ →
      x+s • w ∈ D → (x+s • w)+s • z ∈ D →
      (∃ k ∈ K, dist k w < δ) → (∃ k ∈ K, dist k (w+z) < δ) →
      ‖change f (x+s • w) s z - L z‖ < ε := by
  obtain ⟨δ,hδ,hsmall⟩ := uniform_near_compact hF hK hKT (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro s w z hs hsδ hD hDz hnear hnearz
  rw [moving_remainder_eq]
  have hu := hsmall s w hs hsδ hD hnear
  have huv := hsmall s (w+z) hs hsδ (by simpa [smul_add,add_assoc] using hDz) hnearz
  exact (norm_sub_le _ _).trans_lt (by simpa only [add_halves] using add_lt_add huv hu)

/-- Fréchet differentiability relative to D is sufficient for the tangential
hypothesis. The implication lets applications reuse derivatives from mathlib. -/
theorem of_frechet (hx : x ∈ D) (hf : HasFDerivWithinAt f L D x) :
    HasTangentialDeriv f D T x L := by
  refine ⟨hx,?_⟩
  intro t v u _ ht hp hv hD
  let y := fun n => x+t n • v n
  have hy : Tendsto y atTop (𝓝 x) := by simpa [y] using (ht.smul hv).const_add x
  have h := (hasFDerivWithinAt_iff_tendsto.mp hf).comp (tendsto_nhdsWithin_iff.mpr ⟨hy,hD⟩)
  have hnorm := h.mul hv.norm
  have hrem : Tendsto (fun n => change f x (t n) (v n) - L (v n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    rw [zero_mul] at hnorm
    apply hnorm.congr'
    filter_upwards [hp] with n hn
    have hdiff : y n - x = t n • v n := by simp [y]
    change (‖y n - x‖⁻¹ * ‖f (y n) - f x - L (y n-x)‖)*‖v n‖ = _
    by_cases hv0 : v n = 0
    · simp [y,change,hv0]
    · have hexpr : change f x (t n) (v n) - L (v n) =
          (t n)⁻¹ • ((f (y n) - f x) - t n • L (v n)) := by
        rw [smul_sub,inv_smul_smul₀ hn.ne']
        rfl
      rw [hdiff,map_smul,hexpr,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hn,abs_of_pos (inv_pos.mpr hn)]
      field_simp [hn.ne',norm_ne_zero_iff.mpr hv0]
      ring
  simpa using hrem.add (L.continuous.continuousAt.tendsto.comp hv)

end DRSelection.HadamardDelta
