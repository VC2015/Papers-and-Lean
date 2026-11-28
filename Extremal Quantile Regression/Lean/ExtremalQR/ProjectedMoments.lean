import ExtremalQR.Intermediate
import Mathlib.MeasureTheory.Integral.Prod

/-! # Moments of a finite projection of quantile scores

The same rank determines all quantile hits in one observation. Nested events
therefore generate the cross-level covariance. Under a product law for the rank
and the design, integration separates this covariance from the design moments.
-/

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace ExtremalQR.Intermediate

variable {X R ι : Type*} [MeasurableSpace X] [MeasurableSpace R] [Fintype ι]

/-- A projection over finitely many levels, allowing a different design weight at each level. -/
noncomputable def projectedScore (b : ι → X → ℝ) (A : ι → Set R) (ν : Measure R) (z : X × R) : ℝ :=
  ∑ i, b i z.1 * (eventHit (A i) z.2 - ν.real (A i))

private theorem int_centered (ν : Measure R) [IsProbabilityMeasure ν] {A : Set R} (h : MeasurableSet A) :
    Integrable (fun r => eventHit A r - ν.real A) ν :=
  ((integrable_const (1 : ℝ)).indicator h).sub (integrable_const _)

theorem integral_projectedScore (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure R) [IsProbabilityMeasure ν]
    (b : ι → X → ℝ) (A : ι → Set R) (hb : ∀ i, Integrable (b i) μ) (hA : ∀ i, MeasurableSet (A i)) :
    (∫ z, projectedScore b A ν z ∂(μ.prod ν)) = 0 := by
  unfold projectedScore
  rw [integral_finset_sum _ (fun i _ => (hb i).mul_prod (int_centered ν (hA i)))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_prod_mul (b i) (fun r => eventHit (A i) r - ν.real (A i))]
  unfold eventHit
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator (hA i)) (integrable_const _)]
  simp [eventHit, integral_indicator_const _ (hA i)]

/-- The design cross-moments weight the Brownian-motion kernel min(l,k) in the
leading term. Finite quantile levels contribute the second, quadratic term. -/
theorem integral_projectedScore_sq (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure R) [IsProbabilityMeasure ν]
    (b : ι → X → ℝ) (A : ι → Set R) (l : ι → ℝ) (p : ℝ)
    (hb : ∀ i j, Integrable (fun x => b i x * b j x) μ) (hA : ∀ i, MeasurableSet (A i))
    (hnest : ∀ i j, l i ≤ l j → A i ⊆ A j) (hlevel : ∀ i, ν.real (A i) = p * l i) :
    (∫ z, (projectedScore b A ν z)^2 ∂(μ.prod ν)) =
      p * (∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * min (l i) (l j)) -
      p^2 * (∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * (l i * l j)) := by
  let c (i : ι) (r : R) := eventHit (A i) r - ν.real (A i)
  have hcov (i j : ι) : ∫ r, c i r * c j r ∂ν =
      p * min (l i) (l j) - (p*l i)*(p*l j) := by
    rcases le_total (l i) (l j) with hij|hji
    · simpa [c, hlevel, min_eq_left hij] using
        nested_score_covariance ν (hA i) (hA j) (hnest i j hij)
    · simpa [c, hlevel, min_eq_right hji, mul_comm] using
        nested_score_covariance ν (hA j) (hA i) (hnest j i hji)
  let g (i j : ι) (z : X × R) := (b i z.1 * b j z.1) * (c i z.2 * c j z.2)
  have hg (i j : ι) : Integrable (g i j) (μ.prod ν) := by
    apply (hb i j).mul_prod (g := fun r => c i r * c j r) (ν := ν)
    apply (int_centered ν (hA j)).bdd_mul (int_centered ν (hA i)).aestronglyMeasurable
    refine ⟨1 + |ν.real (A i)|, fun r => ?_⟩
    change ‖eventHit (A i) r - ν.real (A i)‖ ≤ _
    rw [Real.norm_eq_abs]
    apply (abs_sub _ _).trans
    apply add_le_add_right
    by_cases h : r ∈ A i <;> simp [eventHit, h]
  have hsq (z : X × R) : (projectedScore b A ν z)^2 = ∑ i, ∑ j, g i j z := by
    simp only [projectedScore, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [g, c]
    ring
  simp_rw [hsq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hg i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hg _ j)]
  have hterm (i j : ι) : (∫ z, g i j z ∂(μ.prod ν)) = (∫ x, b i x * b j x ∂μ) *
      (p * min (l i) (l j) - (p*l i)*(p*l j)) := by
    rw [← hcov]
    exact integral_prod_mul (fun x => b i x * b j x) (fun r => c i r * c j r)
  simp only [hterm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- After division by the marginal quantile level, the second term tends to zero. -/
theorem projectedScore_sq_ratio (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure R) [IsProbabilityMeasure ν]
    (b : ι → X → ℝ) (A : ℕ → ι → Set R) (l : ι → ℝ) (p : ℕ → ℝ)
    (hb : ∀ i j, Integrable (fun x => b i x * b j x) μ) (hA : ∀ n i, MeasurableSet (A n i))
    (hnest : ∀ n i j, l i ≤ l j → A n i ⊆ A n j)
    (hlevel : ∀ n i, ν.real (A n i) = p n * l i)
    (hp : Tendsto p atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < p n) :
    Tendsto (fun n => (∫ z, (projectedScore b (A n) ν z)^2 ∂(μ.prod ν)) / p n)
      atTop (𝓝 (∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * min (l i) (l j))) := by
  let D := ∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * min (l i) (l j)
  let C := ∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * (l i * l j)
  have h : Tendsto (fun n => D - p n * C) atTop (𝓝 D) := by
    simpa using (tendsto_const_nhds (x := D)).sub (hp.mul_const C)
  apply h.congr'
  filter_upwards [hpos] with n hn
  rw [integral_projectedScore_sq μ ν b (A n) l (p n) hb (hA n) (hnest n) (hlevel n)]
  change D - p n * C = (p n * D - (p n)^2 * C) / p n
  field_simp
  ring

end ExtremalQR.Intermediate
