import ExtremalQR.IntermediateRegression
import ExtremalQR.LevelScores

/-! A nonnegative regression spacing is controlled by its mean. Full rank
controls the squared coefficient norm by the design second moment, and a
bounded design controls each fitted value by the coefficient norm. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : Measure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable (S : IntermediateSample P μ κ Q q K ξ mode)
private abbrev V (d : ℕ) := Fin d → ℝ

theorem abs_design_le {d : ℕ} (B : Fin d → NNReal) (r t : V d) (hr : ∀ j, |r j| ≤ B j) :
    |designFunctional r t| ≤ (∑ j, (B j:ℝ))*‖t‖ := by
  rw [designFunctional_apply, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul (hr j) (norm_le_pi_norm t j) (abs_nonneg _) (B j).coe_nonneg

/-- A common constant bounds every nonnegative linear quantile spacing divided
by its population mean, at every design point. -/
theorem bounded_positive_design {d : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i))
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : V d, (∀ x, 0 ≤ designFunctional (row x) t) →
      ∀ x, designFunctional (row x) t ≤ C*(∫ u, designFunctional (row u) t ∂μ) := by
  obtain ⟨H,_,⟨a,ha,hco⟩,hM⟩ := ExtremalQR.DesignHessian.exists_hessian μ row meas B bound
    (fun _ => 1) measurable_const (lo := 1) (hi := 1) zero_lt_one (fun _ => ⟨le_rfl,le_rfl⟩) rank
  let M := ∑ j, (B j:ℝ)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => (B j).coe_nonneg
  refine ⟨M*(M/a),by positivity,?_⟩
  intro t nonneg x
  by_cases ht : t = 0
  · simp [ht]
  let g := fun x => designFunctional (row x) t
  have mg : Measurable g := by
    simp only [g,designFunctional_apply]
    exact Finset.measurable_sum _ fun j _ => (meas j).mul_const _
  have hbound x : |g x| ≤ M*‖t‖ := abs_design_le B _ _ (fun j => bound j x)
  have gi : Integrable g μ := (integrable_const (M*‖t‖)).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun u => hbound u)
  have g2 : Integrable (fun u => (g u)^2) μ := (integrable_const ((M*‖t‖)^2)).mono'
    (mg.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (nonneg u) (by positivity)).mpr ((le_abs_self _).trans (hbound u)))
  have hi : (∫ u, (g u)^2 ∂μ) ≤ M*‖t‖*(∫ u, g u ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono g2 (gi.const_mul _) fun u => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbound u)) (nonneg u)
  have lower : a*‖t‖^2 ≤ ∫ u, (g u)^2 ∂μ := by simpa [hM, g] using hco t
  have step : a*‖t‖ ≤ M*(∫ u, g u ∂μ) := by
    apply (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr ht)).mp
    calc _ = a*‖t‖^2 := by ring
         _ ≤ _ := lower.trans hi
         _ = _ := by ring
  have hn : ‖t‖ ≤ M/a*(∫ u, g u ∂μ) := by
    calc _ ≤ (M*(∫ u, g u ∂μ))/a := (le_div_iff₀ ha).mpr (by linarith)
         _ = _ := by ring
  exact ((le_abs_self _).trans (hbound x)).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hn hM0)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem sample_size_tendsto : Tendsto (fun n => (S.T n:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ S.count
  filter_upwards [(tendsto_nhdsWithin_iff.mp S.small).1.eventually_lt_const zero_lt_one] with n hn
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hn.le

noncomputable def meanRow {d : ℕ} (row : X → V d) (n : ℕ) (w : Ω) : V d :=
  fun j => (∑ i, row (S.Z n i w).1 j)/(S.T n:ℝ)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem meanRow_bounded {d : ℕ} (row : X → V d) (B : Fin d → NNReal)
    (bound : ∀ j x, |row x j| ≤ B j) (n w j) : |S.meanRow row n w j| ≤ B j := by
  by_cases ht : S.T n = 0
  · simp [meanRow,ht]
  have hn : (0:ℝ) < S.T n := by exact_mod_cast Nat.pos_of_ne_zero ht
  rw [meanRow,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (S.T n)) _ => bound j (S.Z n i w).1)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
theorem design_meanRow {d : ℕ} (row : X → V d) (n w) (t : V d) :
    designFunctional (S.meanRow row n w) t =
      (∑ i, designFunctional (row (S.Z n i w).1) t)/(S.T n:ℝ) := by
  simp only [meanRow,designFunctional_apply,Finset.sum_div,div_mul_eq_mul_div,Finset.sum_mul]
  rw [Finset.sum_comm]

end ExtremalQR.Curvature.IntermediateSample
