import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The three forms of the tail-equivalence factor

Each vector of regression coefficients gives a function on the covariate
support. These functions form a finite-dimensional subspace, so a pointwise
limit of them is again a regression function. This is the linear-algebra
step of Theorem 3.1 and Lemma 9.1(i). The two classification theorems state
explicitly which scalar tail limits they use.
-/

open Filter Topology
open scoped BigOperators

namespace ExtremalQR.Tails

/-- The regression function determined by a finite vector of coefficients. -/
noncomputable def designMap {X : Type*} {d : ℕ} (row : X → Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun b x := ∑ j, row x j * b j
  map_add' b c := by
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a b := by
    funext x
    simp [Finset.mul_sum, mul_left_comm]

section DesignRank

open MeasureTheory
open scoped Matrix

/-- The entries of the uncentered second moment in R2 are the integrals of
the products of the corresponding covariates. -/
noncomputable def secondMoment {X : Type*} [MeasurableSpace X] {d : ℕ}
    (P : Measure X) (row : X → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∫ x, row x j * row x k ∂P

/-- Positive definiteness of the design second moment in R2 gives precisely
the injectivity needed to recover coefficient limits from fitted values. -/
theorem injective_of_secondMoment {X : Type*} [MeasurableSpace X] {d : ℕ}
    (P : Measure X) (row : X → Fin d → ℝ)
    (mom : ∀ j k, Integrable (fun x => row x j * row x k) P)
    (pd : (secondMoment P row).PosDef) : Function.Injective (designMap row) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro b hb
  by_contra hn
  have hmat : secondMoment P row *ᵥ b = 0 := by
    funext j
    change (∑ k, (∫ x, row x j * row x k ∂P) * b k) = 0
    calc
      _ = ∫ x, ∑ k, (row x j * row x k) * b k ∂P := by
        rw [integral_finset_sum Finset.univ (fun k _ => (mom j k).mul_const (b k))]
        simp only [integral_mul_const]
      _ = 0 := by
        apply integral_eq_zero_of_ae
        apply Eventually.of_forall
        intro x
        have hx : ∑ k, row x k * b k = 0 := congrFun hb x
        simp only [mul_assoc, ← Finset.mul_sum, hx, mul_zero, Pi.zero_apply]
  have hpos := pd.2 b hn
  rw [hmat, dotProduct_zero] at hpos
  exact (lt_irrefl 0) hpos

end DesignRank

section Limits

variable {X V I : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise convergence suffices even when the covariate support is infinite.
The topology on the function space is the topology of pointwise convergence. -/
theorem pointwiseLimit (D : V →ₗ[ℝ] (X → ℝ)) (L : Filter I) [L.NeBot]
    (b : I → V) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun t => D (b t) x) L (𝓝 (f x))) :
    ∃ c : V, ∀ x, D c x = f x := by
  have hlim : Tendsto (fun t => D (b t)) L (𝓝 f) := tendsto_pi_nhds.mpr h
  have hmem : ∀ᶠ t in L, D (b t) ∈ LinearMap.range D :=
    Eventually.of_forall (fun t => ⟨b t, rfl⟩)
  haveI := D.finiteDimensional_range
  have hf : f ∈ LinearMap.range D :=
    (LinearMap.range D).closed_of_finiteDimensional.mem_of_tendsto hlim hmem
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun x => congrFun hc x⟩

/-- A full-rank design also identifies the coefficient limit. The argument
uses that evaluation on the support embeds a finite-dimensional space into
the space of its regression functions, as in equation (9.19). -/
theorem coefficientLimit [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] (D : V →ₗ[ℝ] (X → ℝ)) (rank : Function.Injective D)
    (L : Filter I) [L.NeBot] (b : I → V) (f : X → ℝ)
    (h : ∀ x, Tendsto (fun t => D (b t) x) L (𝓝 (f x))) :
    ∃ c : V, (∀ x, D c x = f x) ∧ Tendsto b L (𝓝 c) := by
  obtain ⟨c, hc⟩ := pointwiseLimit D L b f h
  refine ⟨c, hc, ?_⟩
  apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr rank)).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro x
  simpa [Function.comp_def, hc] using h x

/-- On a bounded support, coefficient convergence upgrades to convergence
uniformly over the covariate, as required in Lemma 9.1. The bound on every
coordinate of a design row follows from compact support in the paper. -/
theorem uniformDesignLimit {d : ℕ} (row : X → Fin d → ℝ) (B : ℝ)
    (bound : ∀ x j, |row x j| ≤ B) (L : Filter I)
    (b : I → Fin d → ℝ) (c : Fin d → ℝ) (hb : Tendsto b L (𝓝 c)) :
    TendstoUniformly (fun t => designMap row (b t)) (designMap row c) L := by
  have hcoord (j : Fin d) : Tendsto (fun t => B * |c j - b t j|) L (𝓝 0) := by
    have hj := (tendsto_pi_nhds.mp hb) j
    simpa using (tendsto_const_nhds (x := B)).mul
      (((tendsto_const_nhds (x := c j)).sub hj).abs)
  have hsum : Tendsto (fun t => ∑ j, B * |c j - b t j|) L (𝓝 0) := by
    simpa using (tendsto_finset_sum Finset.univ (fun j _ => hcoord j))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hsum.eventually_lt_const hε] with t ht x
  calc
    dist (designMap row c x) (designMap row (b t) x)
        = |∑ j, row x j * (c j - b t j)| := by
            simp [designMap, Real.dist_eq, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j, |row x j * (c j - b t j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, B * |c j - b t j| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (bound x j) (abs_nonneg _)
    _ < ε := ht

/-- Centering a regression quantile by a scalar subtracts that scalar from
its intercept. Once the normalized conditional quantiles have pointwise
limits, R2 therefore gives a coefficient limit and uniform convergence of
all the fitted values. This is the passage from (9.18) to (9.19). -/
theorem centeredCoefficientLimit {d : ℕ} (row : X → Fin d → ℝ)
    (rank : Function.Injective (designMap row))
    (B : ℝ) (bound : ∀ x j, |row x j| ≤ B)
    (e : Fin d → ℝ) (intercept : ∀ x, designMap row e x = 1)
    (L : Filter I) [L.NeBot] (b : I → Fin d → ℝ) (center scale : I → ℝ)
    (f : X → ℝ)
    (lim : ∀ x, Tendsto (fun t => (designMap row (b t) x - center t) / scale t)
      L (𝓝 (f x))) :
    ∃ c : Fin d → ℝ, (∀ x, designMap row c x = f x) ∧
      Tendsto (fun t => (scale t)⁻¹ • (b t - center t • e)) L (𝓝 c) ∧
      TendstoUniformly (fun t x => (designMap row (b t) x - center t) / scale t) f L := by
  let g := fun t => (scale t)⁻¹ • (b t - center t • e)
  have hg (t : I) (x : X) :
      designMap row (g t) x = (designMap row (b t) x - center t) / scale t := by
    simp [g, map_sub, map_smul, intercept, div_eq_inv_mul]
  have hg' (x : X) : Tendsto (fun t => designMap row (g t) x) L (𝓝 (f x)) := by
    simpa only [hg] using lim x
  obtain ⟨c, hc, hb⟩ := coefficientLimit (designMap row) rank L g f hg'
  refine ⟨c,hc,hb,?_⟩
  simpa only [show (fun t => designMap row (g t)) =
      (fun t x => (designMap row (b t) x - center t) / scale t) from funext₂ hg,
    show designMap row c = f from funext hc]
    using uniformDesignLimit row B bound L g c hb

/-- For a nonzero tail index the normalized residual quantile converges to
`K(x)^ξ`. Passing this limit through the regression model gives the index
vector and its normalization at the reference covariate. -/
theorem powerClassification (D : V →ₗ[ℝ] (X → ℝ)) (μ : X) (K : X → ℝ) (ξ : ℝ)
    (hξ : ξ ≠ 0) (hK : ∀ x, 0 < K x) (hμ : K μ = 1)
    (L : Filter I) [L.NeBot] (g : I → V)
    (hg : ∀ x, Tendsto (fun t => D (g t) x) L (𝓝 ((K x) ^ ξ))) :
    ∃ c : V, D c μ = 1 ∧ ∀ x, 0 < D c x ∧ K x = (D c x) ^ (1 / ξ) := by
  obtain ⟨c, hc⟩ := pointwiseLimit D L g _ hg
  refine ⟨c, by simp [hc, hμ], ?_⟩
  intro x
  rw [hc]
  refine ⟨Real.rpow_pos_of_pos (hK x) _, ?_⟩
  rw [← Real.rpow_mul (hK x).le, mul_one_div_cancel hξ, Real.rpow_one]

/-- For a zero tail index the normalized residual quantile converges to
`-log K(x)`. Exponentiation now recovers the tail-equivalence factor. -/
theorem gumbelClassification (D : V →ₗ[ℝ] (X → ℝ)) (μ : X) (K : X → ℝ)
    (hK : ∀ x, 0 < K x) (hμ : K μ = 1)
    (L : Filter I) [L.NeBot] (g : I → V)
    (hg : ∀ x, Tendsto (fun t => D (g t) x) L (𝓝 (-Real.log (K x)))) :
    ∃ c : V, D c μ = 0 ∧ ∀ x, K x = Real.exp (-(D c x)) := by
  obtain ⟨c, hc⟩ := pointwiseLimit D L g _ hg
  refine ⟨c, by simp [hc, hμ], ?_⟩
  intro x
  simp [hc, Real.exp_log (hK x)]

end Limits

section Spacings

variable {I : Type*} (L : Filter I)

/-- If two quantities have limits after division by a common scale, their
ratio converges to the ratio of the limits. The scale may have either sign. -/
theorem ratioOfNormalized (u v a : I → ℝ) {U V : ℝ} (ha : ∀ᶠ i in L, a i ≠ 0)
    (hu : Tendsto (fun i => u i / a i) L (𝓝 U))
    (hv : Tendsto (fun i => v i / a i) L (𝓝 V)) (hV : V ≠ 0) :
    Tendsto (fun i => u i / v i) L (𝓝 (U / V)) := by
  apply (hu.div hv hV).congr'
  filter_upwards [ha] with i hi
  exact div_div_div_cancel_right₀ hi _ _

/-- When the conditional and rescaled baseline quantiles have the same two
limits in common units, their spacings are equivalent. This gives the
last cancellation in Lemma 9.2(ii) in all three domains. -/
theorem equivalentSpacings (u v U V center a : I → ℝ) {top bottom : ℝ}
    (ha : ∀ᶠ i in L, a i ≠ 0) (hne : top ≠ bottom)
    (hu : Tendsto (fun i => (u i - center i) / a i) L (𝓝 top))
    (hv : Tendsto (fun i => (v i - center i) / a i) L (𝓝 bottom))
    (hU : Tendsto (fun i => (U i - center i) / a i) L (𝓝 top))
    (hV : Tendsto (fun i => (V i - center i) / a i) L (𝓝 bottom)) :
    Tendsto (fun i => (u i - v i) / (U i - V i)) L (𝓝 1) := by
  have hsub (f g : I → ℝ)
      (hf : Tendsto (fun i => (f i - center i) / a i) L (𝓝 top))
      (hg : Tendsto (fun i => (g i - center i) / a i) L (𝓝 bottom)) :
      Tendsto (fun i => (f i - g i) / a i) L (𝓝 (top-bottom)) :=
    (hf.sub hg).congr (fun i => by ring)
  simpa [sub_ne_zero.mpr hne] using
    ratioOfNormalized L _ _ _ ha (hsub u v hu hv) (hsub U V hU hV) (sub_ne_zero.mpr hne)

/-- Under regular variation, a baseline quantile at a multiple of the tail
probability has limit ratio `r` to the original quantile. Its spacing
therefore has limit `r-1` in the same units. -/
theorem powerSpacing (q qm : I → ℝ) {r : ℝ} (hq : ∀ᶠ i in L, q i ≠ 0)
    (hr : Tendsto (fun i => qm i / q i) L (𝓝 r)) :
    Tendsto (fun i => (qm i - q i) / q i) L (𝓝 (r - 1)) := by
  apply (hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr'
  filter_upwards [hq] with i hi
  simp [sub_div, hi]

/-- The nonzero-index spacing ratio in Lemma 9.2(iii) follows from the two
one-dimensional regular-variation limits. Both multipliers may vary along
the filter, provided the stated scalar limits hold. -/
theorem powerSpacingRatio (q qm ql : I → ℝ) (m l ξ : ℝ)
    (hq : ∀ᶠ i in L, q i ≠ 0)
    (hm : Tendsto (fun i => qm i / q i) L (𝓝 (m ^ (-ξ))))
    (hl : Tendsto (fun i => ql i / q i) L (𝓝 (l ^ (-ξ))))
    (hl1 : l ^ (-ξ) ≠ 1) :
    Tendsto (fun i => (qm i - q i) / (ql i - q i)) L
      (𝓝 ((m ^ (-ξ) - 1) / (l ^ (-ξ) - 1))) :=
  ratioOfNormalized L _ _ _ hq (powerSpacing L q qm hq hm)
    (powerSpacing L q ql hq hl) (sub_ne_zero.mpr hl1)

/-- The centered baseline quantile at `lmτ` minus its value at `lτ`
has limit `log m` on the common auxiliary scale. This gives Lemma 9.2(iv)
from the two extended-variation limits based at `τ`. -/
theorem gumbelIteratedSpacing (q ql qlm a : I → ℝ) (l m : ℝ)
    (hl : 0 < l) (hm : 0 < m)
    (hlm : Tendsto (fun i => (qlm i - q i) / a i) L (𝓝 (Real.log (l*m))))
    (hql : Tendsto (fun i => (ql i - q i) / a i) L (𝓝 (Real.log l))) :
    Tendsto (fun i => (qlm i - ql i) / a i) L (𝓝 (Real.log m)) := by
  have h := hlm.sub hql
  rw [Real.log_mul hl.ne' hm.ne', add_sub_cancel_left] at h
  apply h.congr
  intro i
  ring

/-- For nonzero `ξ`, suppose the conditional-to-baseline quantile ratio
converges to `k` at both `τ` and `mτ`, and the baseline quantile ratio
converges to `r ≠ 1`. Then the ratio of conditional and baseline spacings
also tends to `k`, as in Lemma 9.1(v). -/
theorem powerDesignSpacing (q qm y ym : I → ℝ) (k r : ℝ)
    (hq : ∀ᶠ i in L, q i ≠ 0) (hqm : ∀ᶠ i in L, qm i ≠ 0)
    (hb : Tendsto (fun i => qm i / q i) L (𝓝 r))
    (hy : Tendsto (fun i => y i / q i) L (𝓝 k))
    (hym : Tendsto (fun i => ym i / qm i) L (𝓝 k)) (hr : r ≠ 1) :
    Tendsto (fun i => (ym i - y i) / (qm i - q i)) L (𝓝 k) := by
  have hdiff : Tendsto (fun i => (ym i - y i) / q i) L (𝓝 (k*r-k)) := by
    apply ((hym.mul hb).sub hy).congr'
    filter_upwards [hqm] with i hi
    simp [sub_div, div_mul_div_cancel₀ hi]
  have h := ratioOfNormalized L _ _ _ hq hdiff (powerSpacing L q qm hq hb)
    (sub_ne_zero.mpr hr)
  have hkr : (k*r-k)/(r-1) = k := (div_eq_iff (sub_ne_zero.mpr hr)).mpr (by ring)
  simpa only [hkr] using h

/-- In the zero-index case, the conditional shifts at `τ` and `mτ` have
the same limit on the auxiliary scale. Subtracting cancels this shift and
leaves a conditional-to-baseline spacing ratio of one (Lemma 9.1(v)). -/
theorem gumbelDesignSpacing (q qm y ym a : I → ℝ) (k r : ℝ)
    (ha : ∀ᶠ i in L, a i ≠ 0)
    (hb : Tendsto (fun i => (qm i-q i) / a i) L (𝓝 r))
    (hy : Tendsto (fun i => (y i-q i) / a i) L (𝓝 k))
    (hym : Tendsto (fun i => (ym i-qm i) / a i) L (𝓝 k)) (hr : r ≠ 0) :
    Tendsto (fun i => (ym i-y i) / (qm i-q i)) L (𝓝 1) := by
  have h := (hym.add hb).sub hy
  have hd : Tendsto (fun i => (ym i-y i) / a i) L (𝓝 r) := by
    rw [add_sub_cancel_left] at h
    exact h.congr (fun i => by ring)
  simpa [hr] using ratioOfNormalized L _ _ _ ha hd hb hr

end Spacings

end ExtremalQR.Tails
