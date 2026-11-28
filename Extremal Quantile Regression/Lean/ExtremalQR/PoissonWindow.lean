import ExtremalQR.CountTransforms

/-! On a finite window, first draw its Poisson count, then draw the locations
independently from the normalized intensity. We calculate mean counts and
void probabilities directly under this marked sampling law. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess

private theorem poisson_first_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonPMFReal r n) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (poissonPMFRealSum r).mul_left (r : ℝ)
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  simp only [poissonPMFReal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ]
  field_simp
  ring

private theorem poisson_lintegral_nat (r : ℝ≥0) :
    (∫⁻ n : ℕ, ENNReal.ofReal (n : ℝ) ∂poissonMeasure r) = ENNReal.ofReal r := by
  rw [lintegral_countable', ← (poisson_first_sum r).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg n) poissonPMFReal_nonneg)
      (poisson_first_sum r).summable]
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), poissonMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem poisson_integrable_count (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  change (∫⁻ n : ℕ, ‖(n : ℝ)‖ₑ ∂poissonMeasure r) < ∞
  simp_rw [Real.enorm_of_nonneg (Nat.cast_nonneg _)]
  rw [poisson_lintegral_nat]
  exact ENNReal.ofReal_lt_top

theorem poisson_mean_count (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun n => Nat.cast_nonneg n)
    (measurable_of_countable _).aestronglyMeasurable, poisson_lintegral_nat,
    ENNReal.toReal_ofReal r.coe_nonneg]

theorem poisson_pgf (r : ℝ≥0) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∫ n : ℕ, s^n ∂poissonMeasure r) = Real.exp (-((1-s)*r)) := by
  have hi : Integrable (fun n : ℕ => s^n) (poissonMeasure r) := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    exact .of_forall fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 n)]
      exact pow_le_one₀ hs.1 hs.2
  change (∫ n : ℕ, s^n ∂(poissonPMF r).toMeasure) = _
  rw [PMF.integral_eq_tsum _ _ hi]
  have h : HasSum (fun n : ℕ => ((r : ℝ)*s)^n/(n.factorial : ℝ)) (Real.exp (r*s)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  rw [show -((1-s)*r) = -(r:ℝ) + (r:ℝ)*s by ring, Real.exp_add]
  apply ((h.mul_left (Real.exp (-(r : ℝ)))).congr_fun _).tsum_eq
  intro n
  change (ENNReal.ofReal (poissonPMFReal r n)).toReal * s^n = _
  rw [ENNReal.toReal_ofReal poissonPMFReal_nonneg, poissonPMFReal, mul_pow]
  ring

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The coordinates are the marked locations and the number of locations in the window. -/
noncomputable def windowCount (Y : ℕ → Ω → E) (B : Set E) (z : Ω × ℕ) : ℕ :=
  ∑ i ∈ Finset.range z.2, B.indicator (fun _ => 1) (Y i z.1)

theorem measurable_windowCount {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i))
    {B : Set E} (hB : MeasurableSet B) : Measurable (windowCount Y B) := by
  apply measurable_from_prod_countable
  intro n
  change Measurable (fun w => ∑ i ∈ Finset.range n, B.indicator (fun _ => (1 : ℕ)) (Y i w))
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_const (a := (1:ℕ))).indicator hB).comp (hY i)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
private theorem cast_windowCount (Y : ℕ → Ω → E) (B : Set E) (w : Ω) (n : ℕ) :
    (windowCount Y B (w,n) : ℝ) = ∑ i ∈ Finset.range n, (Y i ⁻¹' B).indicator (fun _ => (1 : ℝ)) w := by
  classical
  simp only [windowCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Y i w ∈ B <;> simp [h]

theorem mean_fixed_windowCount (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i)) {B : Set E} (hB : MeasurableSet B)
    {p : ℝ} (hm : ∀ i, P.real (Y i ⁻¹' B) = p) (n : ℕ) :
    (∫ w, (windowCount Y B (w,n) : ℝ) ∂P) = n * p := by
  simp_rw [cast_windowCount]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (hY i hB))]
  simp [integral_indicator_const, hY _ hB, hm]

theorem integrable_windowCount (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ≥0)
    {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i)) {B : Set E} (hB : MeasurableSet B) :
    Integrable (fun z => (windowCount Y B z : ℝ)) (P.prod (poissonMeasure r)) := by
  have hbound : Integrable (fun z : Ω × ℕ => (z.2 : ℝ)) (P.prod (poissonMeasure r)) := by
    apply (integrable_prod_iff' (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd).aestronglyMeasurable)).mpr
    refine ⟨.of_forall fun n => integrable_const (n : ℝ), ?_⟩
    simpa using (poisson_integrable_count r).norm
  apply hbound.mono' ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_windowCount hY hB)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  rintro ⟨w,n⟩
  change ‖(windowCount Y B (w,n) : ℝ)‖ ≤ (n : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), cast_windowCount]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      by_cases h : w ∈ Y i ⁻¹' B <;> simp [h]
    _ = _ := by simp

theorem mean_windowCount (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ≥0)
    {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i)) {B : Set E} (hB : MeasurableSet B)
    {p : ℝ} (hm : ∀ i, P.real (Y i ⁻¹' B) = p) :
    (∫ z, (windowCount Y B z : ℝ) ∂P.prod (poissonMeasure r)) = r * p := by
  rw [integral_prod_symm _ (integrable_windowCount P r hY hB)]
  simp_rw [mean_fixed_windowCount P hY hB hm]
  rw [integral_mul_const, poisson_mean_count]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem fixed_window_no_hits (Y : ℕ → Ω → E) (B : Set E) (n : ℕ) :
    {w | windowCount Y B (w,n) = 0} = ⋂ i ∈ Finset.range n, Y i ⁻¹' Bᶜ := by
  classical
  ext w
  simp only [mem_setOf_eq, windowCount, Finset.sum_eq_zero_iff, mem_iInter, mem_preimage,
    mem_compl_iff]
  exact forall_congr' fun i => forall_congr' fun _ => by
    by_cases h : Y i w ∈ B <;> simp [h]

theorem void_windowCount (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ≥0)
    {Y : ℕ → Ω → E} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    {B : Set E} (hB : MeasurableSet B) {p : ℝ} (hm : ∀ i, P.real (Y i ⁻¹' B) = p) :
    (P.prod (poissonMeasure r)).real {z | windowCount Y B z = 0} =
      Real.exp (-(r*p)) := by
  have hcell := (measurable_windowCount hY hB) (measurableSet_singleton 0)
  let A := {z | windowCount Y B z = 0}
  have hA : MeasurableSet A := hcell
  have hslice (n : ℕ) : P.real {w | windowCount Y B (w,n) = 0} = (1-p)^n := by
    rw [fixed_window_no_hits, measureReal_def, hind.measure_inter_preimage_eq_mul (Finset.range n)
      (sets := fun _ => Bᶜ) (fun _ _ => hB.compl), ENNReal.toReal_prod]
    have hc (i : ℕ) : (P (Y i ⁻¹' Bᶜ)).toReal = 1-p := by
      change P.real ((Y i ⁻¹' B)ᶜ) = _
      rw [measureReal_compl (hY i hB), measureReal_univ_eq_one, hm]
    simp only [hc, Finset.prod_const, Finset.card_range]
  have hinside (n : ℕ) :
      (∫ w, A.indicator (fun _ => (1 : ℝ)) (w,n) ∂P) = (1-p)^n := by
    have heq (w : Ω) : A.indicator (fun _ => (1 : ℝ)) (w,n) =
        {u | windowCount Y B (u,n) = 0}.indicator (fun _ => (1:ℝ)) w := by
      by_cases h : windowCount Y B (w,n) = 0 <;> simp [A,h]
    simp_rw [heq]
    have hmset : MeasurableSet {u | windowCount Y B (u,n) = 0} :=
      hA.preimage (measurable_id.prodMk (measurable_const (a := n)))
    rw [integral_indicator_const _ hmset]
    simpa using hslice n
  have hp₀ : 0 ≤ p := hm 0 ▸ measureReal_nonneg
  have hp₁ : p ≤ 1 := by
    rw [← hm 0]
    simpa using measureReal_mono (μ := P) (subset_univ (Y 0 ⁻¹' B))
  change (P.prod (poissonMeasure r)).real A = _
  rw [← integral_indicator_one hA]
  change (∫ z, A.indicator (fun _ => (1:ℝ)) z ∂P.prod (poissonMeasure r)) = _
  rw [integral_prod_symm _ ((integrable_const (1:ℝ)).indicator hA)]
  change (∫ n, (∫ w, A.indicator (fun _ => (1:ℝ)) (w,n) ∂P) ∂poissonMeasure r) = _
  simp_rw [hinside]
  rw [poisson_pgf r (show 1-p ∈ Icc 0 1 from ⟨by linarith, by linarith⟩)]
  congr 1
  ring

end ExtremalQR.PointProcess
