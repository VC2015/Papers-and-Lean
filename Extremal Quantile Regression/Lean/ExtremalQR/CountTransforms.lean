import ExtremalQR.PointProcess
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Joint transform of empirical counts

For a finite disjoint collection of cells, one observation contributes to at most one
count. This determines the transform of the entire count vector from the marginal cell
probabilities. Equation (9.41) gives their limiting intensities for marked rectangles.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal Function

namespace ExtremalQR.PointProcess

/-- The count of observed points in one cell, regarded as a real number for use in
a Laplace transform. -/
noncomputable def empiricalCount {n : ℕ} {Ω E : Type*} (Y : Fin n → Ω → E)
    (B : Set E) (ω : Ω) : ℝ := ∑ i, (B.indicator (fun _ => (1 : ℝ))) (Y i ω)

private theorem cell_sum_exp {ι E : Type*} [Fintype ι] (B : ι → Set E)
    (hd : Pairwise (Disjoint on B)) (w : ι → ℝ) (y : E) :
    Real.exp (-∑ j, (B j).indicator (fun _ => w j) y) =
      1 - ∑ j, (B j).indicator (fun _ => 1 - Real.exp (-w j)) y := by
  classical
  by_cases hy : ∃ j, y ∈ B j
  · obtain ⟨j, hj⟩ := hy
    have hsum (u : ι → ℝ) : (∑ k, (B k).indicator (fun _ => u k) y) = u j := by
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro b _ hb
        have hyb : y ∉ B b := fun h => Set.disjoint_left.mp (hd hb) h hj
        simp [hyb]
      · simp
    rw [hsum w, hsum (fun j => 1 - Real.exp (-w j))]
    ring
  · push_neg at hy
    simp [hy]

/-- The weighted Laplace transform of counts in disjoint cells converges to that of
independent Poisson counts with means m(j). The marginal assumption is first-order
intensity convergence for each cell. All observations in a row have that cell law. -/
theorem iid_joint_count_laplace {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (Y : (n : ℕ) → Fin n → Ω → E)
    (hY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (ν : ℕ → Measure E) [∀ n, IsProbabilityMeasure (ν n)]
    (B : ι → Set E) (hB : ∀ j, MeasurableSet (B j)) (hd : Pairwise (Disjoint on B))
    (hmarg : ∀ n i j, P.real (Y n i ⁻¹' B j) = (ν n).real (B j))
    (m w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hlim : ∀ j, Tendsto (fun n : ℕ => (n : ℝ) * (ν n).real (B j)) atTop (𝓝 (m j))) :
    Tendsto (fun n => ∫ ω, Real.exp (-(∑ j, w j * empiricalCount (Y n) (B j) ω)) ∂P)
      atTop (𝓝 (Real.exp (-(∑ j, (1 - Real.exp (-w j)) * m j)))) := by
  classical
  let c (j : ι) := 1 - Real.exp (-w j)
  let p (n : ℕ) := ∑ j, c j * (ν n).real (B j)
  let f (y : E) := ∑ j, (B j).indicator (fun _ => w j) y
  have hc₀ (j : ι) : 0 ≤ c j := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hw j)))
  have hc₁ (j : ι) : c j ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hf : Measurable f := Finset.measurable_sum _ (fun j _ => measurable_const.indicator (hB j))
  have hf₀ (y : E) : 0 ≤ f y := Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => hw j) _
  have hp (n : ℕ) : p n ∈ Icc 0 1 := by
    refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hc₀ j) measureReal_nonneg), ?_⟩
    calc
      p n ≤ ∑ j, (ν n).real (B j) := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_left measureReal_nonneg (hc₁ j)
      _ = (ν n).real (⋃ j, B j) := (measureReal_iUnion_fintype hd hB).symm
      _ ≤ 1 := by simpa using (measureReal_mono (μ := ν n) (subset_univ (⋃ j, B j)))
  have hrate : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 (∑ j, c j * m j)) := by
    simp only [p, Finset.mul_sum, mul_left_comm (↑_ : ℝ)]
    apply tendsto_finset_sum
    intro j _
    simpa only [mul_left_comm (c j)] using (hlim j).const_mul (c j)
  have hr : 0 ≤ ∑ j, c j * m j := le_of_tendsto_of_tendsto' tendsto_const_nhds hrate
    (fun n => mul_nonneg (Nat.cast_nonneg n) (hp n).1)
  have hsingle (n : ℕ) (i : Fin n) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-f (Y n i ω))) ∂P).toReal = 1 - p n := by
    have hmeas := Real.continuous_exp.measurable.comp (hf.comp (hY n i)).neg
    rw [← integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun ω => Real.exp (-f (Y n i ω)))
      (.of_forall fun _ => (Real.exp_pos _).le) hmeas.aestronglyMeasurable]
    let A (j : ι) := Y n i ⁻¹' B j
    have hrepr (ω : Ω) : Real.exp (-f (Y n i ω)) =
        1 - ∑ j, (A j).indicator (fun _ => c j) ω := by
      apply (cell_sum_exp B hd w (Y n i ω)).trans
      congr 1
    have hAi (j : ι) : Integrable ((A j).indicator (fun _ => c j)) P :=
      (integrable_const _).indicator ((hY n i) (hB j))
    simp_rw [hrepr]
    rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun j _ => hAi j)),
      integral_finset_sum _ (fun j _ => hAi j)]
    simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul, sub_right_inj]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ ((hY n i) (hB j))]
    change P.real (Y n i ⁻¹' B j) * c j = c j * (ν n).real (B j)
    rw [hmarg, mul_comm]
  have h := iid_laplace_limit P Y hY hind f hf hf₀ p hp hsingle _ hr hrate
  apply h.congr
  intro n
  have hsum (ω : Ω) : (∑ i, f (Y n i ω)) = ∑ j, w j * empiricalCount (Y n) (B j) ω := by
    simp only [f, empiricalCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hy : Y n i ω ∈ B j <;> simp [hy]
  rw [← integral_eq_lintegral_of_nonneg_ae (μ := P) (f := fun ω => Real.exp (-(∑ i, f (Y n i ω))))
    (.of_forall fun _ => (Real.exp_pos _).le)
    (Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ (fun i _ => hf.comp (hY n i))).neg).aestronglyMeasurable]
  simp_rw [hsum]

/-- The one-coordinate transform is calculated from mathlib's Poisson mass function. -/
theorem poisson_laplace_integral (r : ℝ≥0) (w : ℝ) (hw : 0 ≤ w) :
    (∫ k : ℕ, Real.exp (-(w * k)) ∂poissonMeasure r) =
      Real.exp (-((1 - Real.exp (-w)) * r)) := by
  have hint : Integrable (fun k : ℕ => Real.exp (-(w * k))) (poissonMeasure r) := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    exact .of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (mul_nonneg hw (Nat.cast_nonneg k))
  change (∫ k : ℕ, Real.exp (-(w * k)) ∂(poissonPMF r).toMeasure) = _
  rw [PMF.integral_eq_tsum _ _ hint]
  have hs : HasSum (fun k : ℕ => ((r : ℝ) * Real.exp (-w))^k / (k.factorial : ℝ))
      (Real.exp ((r : ℝ) * Real.exp (-w))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  rw [show Real.exp (-((1 - Real.exp (-w)) * r)) =
    Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp (-w)) by
      rw [← Real.exp_add]; congr 1; ring]
  apply ((hs.mul_left (Real.exp (-(r : ℝ)))).congr_fun _).tsum_eq
  intro k
  change (ENNReal.ofReal (poissonPMFReal r k)).toReal * Real.exp (-(w * k)) = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg, poissonPMFReal, mul_pow,
    show -(w*(k:ℝ)) = (k:ℝ)*(-w) by ring, Real.exp_nat_mul]
  ring

/-- The joint transform on the right of the empirical limit is the integral under
the product of the Poisson laws, one independent coordinate per cell. -/
theorem product_poisson_laplace {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) :
    (∫ z : ι → ℕ, Real.exp (-(∑ j, w j * z j))
      ∂(Measure.pi (fun j => poissonMeasure (r j)))) =
      Real.exp (-(∑ j, (1 - Real.exp (-w j)) * (r j : ℝ))) := by
  let M : ι → MeasureSpace ℕ := fun j => ⟨poissonMeasure (r j)⟩
  have h := @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => ℕ)
    (fun j k => Real.exp (-(w j * k))) M (fun j => by
      change SigmaFinite (poissonMeasure (r j)); infer_instance)
  change (∫ z : ι → ℕ, ∏ j, Real.exp (-(w j * z j)) ∂(Measure.pi (fun j => poissonMeasure (r j)))) =
    ∏ j, ∫ k : ℕ, Real.exp (-(w j * k)) ∂poissonMeasure (r j) at h
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, h, poisson_laplace_integral _ _ (hw _)]

end ExtremalQR.PointProcess
