import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Integration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Rare events and the limiting intensity

Section 9.4 identifies the limiting point process through its probabilities of empty
sets and its expected counts. We first establish the empty-set limit for independent
observations. For dependent blocks we quantify the accumulation of factorization errors.
We then calculate the limiting intensity on a marked rectangle from its two endpoint tails.
-/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators symmDiff ENNReal

namespace ExtremalQR.PointProcess

/-- A power on the unit interval changes by at most its exponent times the change
in its base. This allows an arbitrary row probability to replace the exact rate λ/n. -/
private theorem pow_distance (a b : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ |a - b| * n := by
  apply (abs_pow_sub_pow_le a b n).trans
  refine mul_le_of_le_one_right (by positivity) ?_
  apply pow_le_one₀ (le_trans (abs_nonneg a) (le_max_left _ _))
  rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1]
  exact max_le ha.2 hb.2

/-- If the expected number of rare hits tends to λ, the product of the row's
no-hit probabilities tends to the Poisson void probability. Zero intensity is allowed. -/
theorem tendsto_noHitPower (p : ℕ → ℝ) (rate : ℝ) (hr : 0 ≤ rate)
    (hp : ∀ n, p n ∈ Icc 0 1)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 rate)) :
    Tendsto (fun n => (1 - p n) ^ n) atTop (𝓝 (Real.exp (-rate))) := by
  apply (tendsto_one_plus_div_pow_exp (-rate)).congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (g := fun n : ℕ => |(n : ℝ) * p n - rate|)
  · have hlarge : ∀ᶠ n : ℕ in atTop, max 0 rate < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [hlarge] with n hn
    have hnpos : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
    have hrate : rate ≤ (n : ℝ) := ((le_max_right _ _).trans_lt hn).le
    have hq : rate / n ∈ Icc 0 1 := ⟨div_nonneg hr hnpos.le, (div_le_one hnpos).2 hrate⟩
    have h₁ : 1 + -rate / n ∈ Icc (0 : ℝ) 1 := by
      rw [neg_div]; constructor <;> linarith [hq.1, hq.2]
    have h₂ : 1 - p n ∈ Icc 0 1 := ⟨sub_nonneg.mpr (hp n).2, sub_le_self _ (hp n).1⟩
    rw [Real.dist_eq]
    apply (pow_distance _ _ h₁ h₂ n).trans
    apply le_of_eq
    calc
      _ = |(1 + -rate / n - (1 - p n)) * (n : ℝ)| := by rw [abs_mul, abs_of_pos hnpos]
      _ = |(n : ℝ) * p n - rate| := by
        congr 1
        field_simp
        ring
  · exact (tendsto_iff_dist_tendsto_zero.mp hmean)

/-- In each row, independent measurements hit a measurable set with the same probability.
Their probability of missing it on every draw tends to exp(-λ). -/
theorem iid_void_limit {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : (n : ℕ) → Fin n → Ω → E)
    (A : ℕ → Set E) (hA : ∀ n, MeasurableSet (A n))
    (hY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Icc 0 1)
    (hmarg : ∀ n i, P.real ((Y n i) ⁻¹' (A n)) = p n)
    (rate : ℝ) (hr : 0 ≤ rate)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 rate)) :
    Tendsto (fun n => P.real (⋂ i, (Y n i) ⁻¹' (A n)ᶜ)) atTop
      (𝓝 (Real.exp (-rate))) := by
  apply (tendsto_noHitPower p rate hr hp hmean).congr
  intro n
  have hfac := (hind n).measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin n))
    (sets := fun _ => (A n)ᶜ) (fun _ _ => (hA n).compl)
  simp only [Finset.mem_univ, iInter_true] at hfac
  change _ = (P _).toReal
  rw [hfac, ENNReal.toReal_prod]
  have hprob (i : Fin n) : (P ((Y n i) ⁻¹' (A n)ᶜ)).toReal = 1 - p n := by
    change P.real (((Y n i) ⁻¹' A n)ᶜ) = _
    rw [measureReal_compl ((hY n i) (hA n)), measureReal_univ_eq_one, hmarg]
  simp only [hprob, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Independent observations also give convergence of the Laplace transform of the
empirical sum of a measurable test function. Here p is one minus the single-observation
Laplace transform, so n p is its integrated intensity at sample size n. -/
theorem iid_laplace_limit {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : (n : ℕ) → Fin n → Ω → E)
    (hY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (f : E → ℝ) (hf : Measurable f) (_hf_nonneg : ∀ y, 0 ≤ f y) (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Icc 0 1)
    (hmarg : ∀ n i, (∫⁻ ω, ENNReal.ofReal (Real.exp (-f (Y n i ω))) ∂P).toReal = 1 - p n)
    (rate : ℝ) (hr : 0 ≤ rate)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 rate)) :
    Tendsto (fun n => (∫⁻ ω, ENNReal.ofReal (Real.exp (-(∑ i, f (Y n i ω)))) ∂P).toReal)
      atTop (𝓝 (Real.exp (-rate))) := by
  apply (tendsto_noHitPower p rate hr hp hmean).congr
  intro n
  let g : E → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-f y))
  have hg : Measurable g := (Real.continuous_exp.measurable.comp hf.neg).ennreal_ofReal
  have hfac := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i => g ∘ Y n i) ((hind n).comp (fun _ => g) (fun _ => hg))
    (fun i => hg.comp (hY n i))
  have hprod (ω : Ω) : ENNReal.ofReal (Real.exp (-(∑ i, f (Y n i ω)))) =
      ∏ i, (g ∘ Y n i) ω := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    rfl
  simp_rw [hprod]
  rw [hfac, ENNReal.toReal_prod]
  simp [g, Function.comp_def, hmarg]

/-- The zero-intensity argument in Lemma 9.4 requires no independence. The sum
of the event probabilities bounds the chance of observing any hit. -/
theorem void_limit_of_zero_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : (n : ℕ) → Fin n → Set Ω)
    (hm : ∀ n i, MeasurableSet (A n i))
    (hmean : Tendsto (fun n => ∑ i, P.real (A n i)) atTop (𝓝 0)) :
    Tendsto (fun n => P.real (⋃ i, A n i)ᶜ) atTop (𝓝 1) := by
  have hz : Tendsto (fun n => P.real (⋃ i, A n i)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_iUnion_fintype_le (A n)) hmean
  simp_rw [measureReal_compl (MeasurableSet.iUnion (hm _)), measureReal_univ_eq_one]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hz

/-- If each successive block introduces a factorization error of at most δ,
the error after k blocks is at most kδ. Here q is the no-hit probability of one block. -/
theorem block_void_error (v : ℕ → ℝ) (q δ : ℝ) (hq : q ∈ Icc 0 1)
    (hzero : v 0 = 1) (k : ℕ) (hstep : ∀ j < k, |v (j + 1) - v j * q| ≤ δ) :
    |v k - q ^ k| ≤ k * δ := by
  induction k with
  | zero => simp [hzero]
  | succ j ih =>
    have hprev := ih (fun i hi => hstep i (by omega))
    calc
      _ = |(v (j + 1) - v j * q) + (v j - q ^ j) * q| := by
        rw [pow_succ]; congr 1; ring
      _ ≤ |v (j + 1) - v j * q| + |(v j - q ^ j) * q| := abs_add_le .. 
      _ ≤ δ + |v j - q ^ j| := by
        rw [abs_mul, abs_of_nonneg hq.1]
        exact add_le_add (hstep _ (Nat.lt_succ_self _)) (mul_le_of_le_one_right (abs_nonneg _) hq.2)
      _ ≤ _ := by rw [Nat.cast_succ]; linarith


/-- The probability of a hit differs from the sum of the individual hit probabilities
by at most the sum of all pairwise intersections. Stationarity turns the double sum into
the lag-weighted sum in Lemma 9.4(c). -/
theorem block_hit_bonferroni {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hm : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    (∑ i ∈ Finset.range k, P.real (A i)) - P.real (⋃ i ∈ Finset.range k, A i) ≤
      ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, P.real (A i ∩ A j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinc := measureReal_union_add_inter (μ := P)
      (s := ⋃ i ∈ Finset.range k, A i) (hm k)
    have hpair : P.real ((⋃ i ∈ Finset.range k, A i) ∩ A k) ≤
        ∑ i ∈ Finset.range k, P.real (A i ∩ A k) := by
      simpa only [iUnion_inter] using
        (measureReal_biUnion_finset_le (μ := P) (Finset.range k) (fun i => A i ∩ A k))
    simp only [Finset.sum_range_succ]
    have hu : (⋃ i ∈ Finset.range (k+1), A i) = (⋃ i ∈ Finset.range k, A i) ∪ A k := by
      rw [Finset.range_succ]
      simp [union_comm]
    rw [hu]
    linarith

/-- The expected number of nonempty blocks has the same limit as the sum of the
expected hit counts if the total pair-intersection budget vanishes. The argument
only uses the one-block law and allows unequal probabilities within that block. -/
theorem block_intensity_of_anticlustering {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → ℕ → Set Ω) (hA : ∀ n i, MeasurableSet (A n i))
    (k : ℕ → ℕ) (rate : ℝ)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * ∑ i ∈ Finset.range (k n), P.real (A n i))
      atTop (𝓝 rate))
    (hpairs : Tendsto (fun n : ℕ => (n : ℝ) * ∑ j ∈ Finset.range (k n),
      ∑ i ∈ Finset.range j, P.real (A n i ∩ A n j)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * P.real (⋃ i ∈ Finset.range (k n), A n i))
      atTop (𝓝 rate) := by
  apply hmean.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ hpairs
  intro n
  have hle := measureReal_biUnion_finset_le (μ := P) (Finset.range (k n)) (A n)
  rw [Real.dist_eq, ← mul_sub, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hle))]
  exact mul_le_mul_of_nonneg_left (block_hit_bonferroni P (A n) (hA n) (k n)) (Nat.cast_nonneg n)

/-- For a triangular array of separated blocks, the void probability tends to the
Poisson value if the total factorization error vanishes and the expected number of
nonempty blocks converges. The first hypothesis applies on each row under study. -/
theorem dependent_blocks_void_limit (v : ℕ → ℕ → ℝ) (p δ : ℕ → ℝ)
    (hp : ∀ n, p n ∈ Icc 0 1) (hzero : ∀ n, v n 0 = 1)
    (hstep : ∀ n j, j < n → |v n (j+1) - v n j * (1-p n)| ≤ δ n)
    (rate : ℝ) (hr : 0 ≤ rate)
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 rate))
    (herr : Tendsto (fun n : ℕ => (n : ℝ) * δ n) atTop (𝓝 0)) :
    Tendsto (fun n => v n n) atTop (𝓝 (Real.exp (-rate))) := by
  apply (tendsto_noHitPower p rate hr hp hmean).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ herr
  intro n
  rw [dist_comm, Real.dist_eq]
  exact block_void_error (v n) (1-p n) (δ n)
    ⟨sub_nonneg.mpr (hp n).2, sub_le_self _ (hp n).1⟩ (hzero n) n (hstep n)

/-- Equation (9.41) on a single covariate rectangle. At each endpoint the
conditional-to-reference CDF ratio tends to K(x); the two scaled reference CDFs
tend to the corresponding values of h. Domination permits integration. -/
theorem rectangle_intensity_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : Set X) (rL rU : ℕ → X → ℝ) (sL sU : ℕ → ℝ) (K env : X → ℝ)
    (lo hi : ℝ)
    (hsL : Tendsto sL atTop (𝓝 lo)) (hsU : Tendsto sU atTop (𝓝 hi))
    (hrL : ∀ᵐ x ∂(μ.restrict B), Tendsto (fun n => rL n x) atTop (𝓝 (K x)))
    (hrU : ∀ᵐ x ∂(μ.restrict B), Tendsto (fun n => rU n x) atTop (𝓝 (K x)))
    (hm : ∀ n, AEStronglyMeasurable (fun x => rU n x * sU n - rL n x * sL n) (μ.restrict B))
    (he : IntegrableOn env B μ)
    (hdom : ∀ n, ∀ᵐ x ∂(μ.restrict B), |rU n x * sU n - rL n x * sL n| ≤ env x) :
    Tendsto (fun n => ∫ x in B, rU n x * sU n - rL n x * sL n ∂μ) atTop
      (𝓝 (∫ x in B, K x * (hi - lo) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence env hm he hdom
  filter_upwards [hrL, hrU] with x hxL hxU
  simpa only [mul_sub] using (hxU.mul hsU).sub (hxL.mul hsL)

/-- Under the mapping in Lemma 9.5(ii), a marked rectangle has a preimage whose
arrival-time fiber is (K(x)h(l), K(x)h(u)]. Integration of the fiber lengths gives
the required factor K. The mark coordinate is placed first. -/
theorem marked_rectangle_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : Set X) (hB : MeasurableSet B) (K : X → ℝ) (hK : Measurable K)
    (lo hi : ℝ) :
    (μ.prod volume) {z : X × ℝ | z.1 ∈ B ∧ z.2 ∈ Ioc (K z.1 * lo) (K z.1 * hi)} =
      ∫⁻ x in B, ENNReal.ofReal (K x * (hi - lo)) ∂μ := by
  classical
  have hm : MeasurableSet {z : X × ℝ | z.1 ∈ B ∧ z.2 ∈ Ioc (K z.1 * lo) (K z.1 * hi)} :=
    (hB.preimage measurable_fst).inter
      ((measurableSet_lt ((hK.comp measurable_fst).mul_const lo) measurable_snd).inter
       (measurableSet_le measurable_snd ((hK.comp measurable_fst).mul_const hi)))
  rw [Measure.prod_apply hm, ← lintegral_indicator hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B <;> simp [hx, mul_sub, Set.preimage]
  exact Real.volume_Ioc

/-- Two thresholds for the same observation give comparable events on a fixed
covariate cell. The change in the probability of any hit is then bounded by the
sum of changes in the individual marginal probabilities. Empty events may pad
the shorter row. This bound does not require independence. -/
theorem nested_event_union_difference {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] (A B : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ i, A i ⊆ B i ∨ B i ⊆ A i) :
    |P.real (⋃ i, A i) - P.real (⋃ i, B i)| ≤ ∑ i, |P.real (A i) - P.real (B i)| := by
  calc
    _ ≤ P.real ((⋃ i, A i) ∆ (⋃ i, B i)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (MeasurableSet.iUnion hA).nullMeasurableSet
        (MeasurableSet.iUnion hB).nullMeasurableSet
    _ ≤ P.real (⋃ i, A i ∆ B i) := measureReal_mono iSup_symmDiff_iSup_le
    _ ≤ ∑ i, P.real (A i ∆ B i) := measureReal_iUnion_fintype_le _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rcases h i with hi | hi
      · rw [symmDiff_of_le hi, measureReal_diff hi (hA i),
          abs_of_nonpos (sub_nonpos.mpr (measureReal_mono hi))]
        ring
      · rw [symmDiff_of_ge hi, measureReal_diff hi (hB i),
          abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hi))]

/-- For s(n) asymptotic to n, the shared s(n) observations contribute vanishing
threshold-change error, and the remaining observations contribute vanishing hit mass.
Together with the finite union estimate this supplies interpolation for one endpoint. -/
theorem threshold_interpolation_budget (s : ℕ → ℕ) (p : ℕ → ℝ) (rate : ℝ)
    (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 1))
    (hmean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => (s n : ℝ) * |p n - p (s n)| +
      ((n : ℝ) - s n) * p n) atTop (𝓝 0) := by
  have hboth : Tendsto (fun n => (s n : ℝ) * p n) atTop (𝓝 rate) := by
    have h := hratio.mul hmean
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have h1 := (hboth.sub (hmean.comp hs)).abs
  have h2 := hmean.sub hboth
  simp only [sub_self, abs_zero] at h1 h2
  have h := h1.add h2
  simp only [add_zero] at h
  apply h.congr
  intro n
  change |(s n : ℝ)*p n - (s n : ℝ)*p (s n)| + ((n : ℝ)*p n - (s n : ℝ)*p n) = _
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (s n)), sub_mul]

end ExtremalQR.PointProcess
