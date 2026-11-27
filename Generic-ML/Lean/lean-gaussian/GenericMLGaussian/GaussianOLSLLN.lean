import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! A uniform weak law for independent triangular-array rows, allowing the
probability space and the law of the summands to change with the sample size. -/
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Topology
namespace GenericML.GaussianOLSLLN
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
def sampleMean {n : ℕ} (X : Fin n → Ω → ℝ) (w : Ω) := (∑ i, X i w) / (n:ℝ)

omit [IsProbabilityMeasure μ] in
theorem integrable_mean {n : ℕ} (X : Fin n → Ω → ℝ) (h : ∀ i, Integrable (X i) μ) :
    Integrable (sampleMean X) μ :=
  (integrable_finsetSum univ fun i _ => h i).div_const _

omit [IsProbabilityMeasure μ] in
theorem integral_mean {n : ℕ} (X : Fin n → Ω → ℝ) (h : ∀ i, Integrable (X i) μ) :
    (∫ w, sampleMean X w ∂μ) = (∑ i, ∫ w,X i w ∂μ)/(n:ℝ) := by
  simp only [sampleMean, integral_div, integral_finsetSum _ (fun i _ => h i)]

private theorem mean_deviation_bound {n : ℕ} (hn : 0<n) (X : Fin n → Ω → ℝ)
    (h : ∀ i, MemLp (X i) 2 μ) (ind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    {M : ℝ} (hb : ∀ i w, |X i w| ≤ M) {a : ℝ} (ha : 0<a) :
    (∫ w, |sampleMean X w - ∫ u,sampleMean X u ∂μ| ∂μ) ≤ a + M^2 / (a*n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have im (i : Fin n) := (h i).integrable one_le_two
  let Z := sampleMean X
  have hZ : MemLp Z 2 μ := by
    change MemLp (fun w => (∑ i,X i w)/(n:ℝ)) 2 μ
    simpa only [div_eq_inv_mul] using (memLp_finsetSum univ (fun i _ => h i)).const_mul (n:ℝ)⁻¹
  have ltV (i : Fin n) : variance (X i) μ ≤ M^2 := by
    apply (variance_le_expectation_sq (h i).1).trans
    have hi : Integrable (fun w => X i w ^ 2) μ := (h i).integrable_sq
    have b := integral_mono hi (integrable_const (μ:=μ) (M^2)) (fun w => by
      have := sq_le_sq' (abs_le.mp (hb i w)).1 (abs_le.mp (hb i w)).2
      exact this)
    simpa only [Pi.pow_apply, integral_const, probReal_univ, one_smul] using b
  have vr : variance Z μ ≤ M^2 / n := by
    have heq : Z = (n:ℝ)⁻¹ • (∑ i,X i) := by
      funext w; simp [Z,sampleMean,div_eq_inv_mul, Finset.sum_apply]
    rw [heq, variance_smul, IndepFun.variance_sum (fun i _ => h i) (fun i _ j _ hij => ind hij)]
    have bs := Finset.sum_le_sum (s:=univ) (fun i _ => ltV i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bs
    calc
      _ ≤ ((n:ℝ)⁻¹)^2 * ((n:ℝ)*M^2) := mul_le_mul_of_nonneg_left bs (sq_nonneg _)
      _ = _ := by field_simp
  let centered := fun w => Z w-∫ u,Z u ∂μ
  have ic : Integrable (fun w => |centered w|) μ := ((hZ.integrable one_le_two).sub (integrable_const _)).abs
  have isq : Integrable (fun w => centered w ^ 2) μ := (hZ.sub (memLp_const _)).integrable_sq
  have bound (w) : |centered w| ≤ a + centered w ^ 2 / a := by
    apply (sub_le_iff_le_add').mp
    apply (le_div_iff₀ ha).2
    nlinarith [sq_nonneg (|centered w| - a),sq_abs (centered w),sq_nonneg a]
  have b := integral_mono ic ((integrable_const a).add (isq.div_const a)) bound
  simp only [Pi.add_apply] at b
  rw [integral_add (integrable_const a) (isq.div_const a), integral_div] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  have ev : (∫ w, centered w^2 ∂μ) = variance Z μ := (variance_eq_integral hZ.1.aemeasurable).symm
  rw [ev] at b
  calc
    _ ≤ _ := b
    _ ≤ a + (M^2 / (n:ℝ)) / a := add_le_add (le_refl _) (div_le_div_of_nonneg_right vr ha.le)
    _ = _ := by ring

private theorem tailL1 (X : Ω → ℝ) (iX : Integrable X μ) {η M C : ℝ} (hη : 0<η) (hM : 0<M)
    (mom : Integrable (fun w => |X w|^(1+η)) μ) (bound : (∫ w, |X w|^(1+η) ∂μ) ≤ C) :
    (∫ w, |X w-truncation X M w| ∂μ) ≤ C / M^η := by
  have hm : 0 < M^η := Real.rpow_pos_of_pos hM _
  have step (w) : |X w-truncation X M w| ≤ |X w|^(1+η) / M^η := by
    by_cases h : |X w| < M
    · rw [truncation_eq_self h, sub_self, abs_zero]; positivity
    · have hle := le_of_not_gt h
      have b := Real.rpow_le_rpow hM.le hle hη.le
      have hval : |X w-truncation X M w| ≤ |X w| := by
        unfold truncation
        simp only [Function.comp_apply, Set.indicator]
        split <;> simp
      apply hval.trans
      rw [le_div_iff₀ hm, Real.rpow_add (hM.trans_le hle), Real.rpow_one]
      exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  have h := integral_mono (iX.sub iX.1.integrable_truncation).abs (mom.div_const _) step
  rw [integral_div] at h
  exact h.trans (div_le_div_of_nonneg_right bound hm.le)

/-- Truncating at M leaves at most twice the L¹ tail error, while the bounded
part has variance at most M²/n. All constants are uniform in the row law. -/
theorem rawMeanBoundAverage {n : ℕ} (hn : 0<n) (X : Fin n → Ω → ℝ)
    (iX : ∀ i, Integrable (X i) μ) (ind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    {η C M a : ℝ} (hη : 0<η) (hM : 0<M) (ha : 0<a)
    (mom : ∀ i, Integrable (fun w => |X i w|^(1+η)) μ)
    (bound : (∑ i, ∫ w, |X i w|^(1+η) ∂μ)/(n:ℝ) ≤ C) :
    (∫ w, |sampleMean X w-∫ u,sampleMean X u ∂μ| ∂μ) ≤
      a+M^2/(a*n)+2*(C/M^η) := by
  let T := fun i => truncation (X i) M
  let R := fun i w => X i w-T i w
  have it (i) : MemLp (T i) 2 μ := (iX i).1.memLp_truncation
  have ir (i) : Integrable (R i) μ := (iX i).sub ((it i).integrable one_le_two)
  have indT : Pairwise (fun i j => IndepFun (T i) (T j) μ) :=
    fun i j hij => (ind hij).comp (measurable_id.indicator measurableSet_Ioc)
      (measurable_id.indicator measurableSet_Ioc)
  have bt := mean_deviation_bound μ hn T it indT
    (fun i w => (abs_truncation_le_bound (X i) M w).trans_eq (abs_of_pos hM)) ha
  have hr : (∫ w, |sampleMean R w| ∂μ) ≤ C/M^η := by
    have step (w) : |sampleMean R w| ≤ sampleMean (fun i z => |R i z|) w := by
      unfold sampleMean
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    have b := integral_mono (integrable_mean μ R ir).abs (integrable_mean μ _ (fun i => (ir i).abs)) step
    rw [integral_mean μ _ (fun i => (ir i).abs)] at b
    have s := sum_le_sum (s:=univ)
      (fun i _ => tailL1 μ _ (iX i) hη hM (mom i) le_rfl)
    apply b.trans
    change (∑ i, ∫ w, |R i w| ∂μ) / (n:ℝ) ≤ C/M^η
    apply (div_le_div_of_nonneg_right s (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
    rw [← sum_div, div_right_comm]
    exact div_le_div_of_nonneg_right bound (Real.rpow_nonneg hM.le _)
  have splitMean (w) : sampleMean X w = sampleMean T w+sampleMean R w := by
    simp only [sampleMean,R,Finset.sum_sub_distrib]; ring
  have iT := integrable_mean μ T (fun i => (it i).integrable one_le_two)
  have iR := integrable_mean μ R ir
  have es : (∫ w,sampleMean X w ∂μ) = (∫ w,sampleMean T w ∂μ)+(∫ w,sampleMean R w ∂μ) := by
    simp only [splitMean]; exact integral_add iT iR
  let dt := fun w => |sampleMean T w-∫ z,sampleMean T z ∂μ|
  let dr := fun w => |sampleMean R w|
  let er := |∫ z,sampleMean R z ∂μ|
  have idt : Integrable dt μ := (iT.sub (integrable_const _)).abs
  have step (w) : |sampleMean X w-∫ z,sampleMean X z ∂μ| ≤ dt w + dr w + er := by
    rw [splitMean,es]
    dsimp [dt,dr,er]
    calc
      _ = |(sampleMean T w-∫ z,sampleMean T z ∂μ)+sampleMean R w-(∫ z,sampleMean R z ∂μ)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
  have ans := integral_mono ((integrable_mean μ X iX).sub (integrable_const _)).abs
    ((idt.add iR.abs).add (integrable_const er)) step
  simp only [Pi.add_apply] at ans
  have hadd := integral_add (idt.add iR.abs) (integrable_const er)
  simp only [Pi.add_apply] at hadd
  rw [hadd, integral_add idt iR.abs] at ans
  simp only [integral_const, probReal_univ, one_smul] at ans
  have be : er ≤ C/M^η := (abs_integral_le_integral_abs).trans hr
  change (∫ w,dt w ∂μ) ≤ _ at bt
  change (∫ w,dr w ∂μ) ≤ _ at hr
  change (∫ w, |sampleMean X w-∫ u,sampleMean X u ∂μ| ∂μ) ≤ (∫ w,dt w ∂μ)+(∫ w,dr w ∂μ)+er at ans
  linarith

/-- A uniform coordinate envelope implies the average moment condition. -/
theorem rawMeanBound {n : ℕ} (hn : 0<n) (X : Fin n → Ω → ℝ)
    (iX : ∀ i, Integrable (X i) μ) (ind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    {η C M a : ℝ} (hη : 0<η) (hM : 0<M) (ha : 0<a)
    (mom : ∀ i, Integrable (fun w => |X i w|^(1+η)) μ)
    (bound : ∀ i, (∫ w, |X i w|^(1+η) ∂μ) ≤ C) :
    (∫ w, |sampleMean X w-∫ u,sampleMean X u ∂μ| ∂μ) ≤
      a+M^2/(a*n)+2*(C/M^η) := by
  apply rawMeanBoundAverage μ hn X iX ind hη hM ha mom
  apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => bound i)

/-- For any error and probability tolerance, one sample-size threshold works
for every row law with the stated moment envelope, on any probability space. -/
theorem uniformWeakLawAverage {η C ε p : ℝ} (hη : 0<η) (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
      (X : Fin n → Ω' → ℝ) (_ : ∀ i, Integrable (X i) ν)
      (_ : Pairwise (fun i j => IndepFun (X i) (X j) ν))
      (_ : ∀ i, Integrable (fun w => |X i w|^(1+η)) ν)
      (_ : (∑ i, ∫ w, |X i w|^(1+η) ∂ν)/(n:ℝ) ≤ C),
      ν.real {w | ε ≤ |sampleMean X w - ∫ z, sampleMean X z ∂ν|} ≤ p := by
  let a := ε*p/4
  have ha : 0 < a := by dsimp [a]; positivity
  have lim : Tendsto (fun b : ℝ => C/b^η) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hη)
  obtain ⟨M, hM, htail⟩ := ((eventually_gt_atTop (0:ℝ)).and (lim.eventually (gt_mem_nhds ha))).exists
  have lim2 : Tendsto (fun n : ℕ => M^2/(a*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and (lim2.eventually (gt_mem_nhds ha)))
  refine ⟨N,?_⟩
  intro n hn Ω' _ ν _ X iX ind mom bound
  obtain ⟨hn',hs⟩ := hN n hn
  have l1 := rawMeanBoundAverage ν hn' X iX ind hη hM ha mom bound
  have imp := mul_meas_ge_le_integral_of_nonneg (μ:=ν)
    (f := fun w => |sampleMean X w - ∫ z,sampleMean X z ∂ν|)
    (ae_of_all _ (fun _ => abs_nonneg _)) ((integrable_mean ν X iX).sub (integrable_const _)).abs ε
  apply le_of_mul_le_mul_left (a := ε) _ hε
  dsimp only [a] at hs htail l1
  linarith

/-- Specialization to a common moment envelope on every summand. -/
theorem uniformWeakLaw {η C ε p : ℝ} (hη : 0<η) (hε : 0<ε) (hp : 0<p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
      (X : Fin n → Ω' → ℝ) (_ : ∀ i, Integrable (X i) ν)
      (_ : Pairwise (fun i j => IndepFun (X i) (X j) ν))
      (_ : ∀ i, Integrable (fun w => |X i w|^(1+η)) ν)
      (_ : ∀ i, (∫ w, |X i w|^(1+η) ∂ν) ≤ C),
      ν.real {w | ε ≤ |sampleMean X w - ∫ z, sampleMean X z ∂ν|} ≤ p := by
  obtain ⟨N, hN⟩ := uniformWeakLawAverage (C := C) hη hε hp
  refine ⟨max N 1, ?_⟩
  intro n hn Ω' _ ν _ X iX ind mom bound
  have hn' : 0 < n := by omega
  apply hN n (le_trans (le_max_left _ _) hn) ν X iX ind mom
  apply (div_le_iff₀ (by exact_mod_cast hn' : 0 < (n:ℝ))).mpr
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => bound i)

end
end GenericML.GaussianOLSLLN
