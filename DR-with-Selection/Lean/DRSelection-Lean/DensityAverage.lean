import ProbabilityDensity
import Plackett
import GaussianRepresentation
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian.Plackett

private theorem measurable_curve (m : ℝ) (R : ℝ → ℝ) (hR : Measurable R) :
    Measurable (fun v => curve m v (R v)) := by
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.2.1 ≤ p.1 ∧ R p.1 * p.2.1 + Real.sqrt (1-(R p.1)^2) * p.2.2 ≤ m}
  have hsecond : Measurable (fun p : ℝ × (ℝ × ℝ) => R p.1 * p.2.1 + Real.sqrt (1-(R p.1)^2) * p.2.2) := by fun_prop
  have hs : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
    (measurableSet_le hsecond measurable_const)
  exact (measurable_measure_prodMk_left (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)) hs).ennreal_toReal

/-- If local correlations tend almost everywhere to a constant, their density-weighted
averages tend to the same constant. The bound integrates over both scores and permits
singular correlations. -/
theorem average_tendsto (m k : ℝ) (hk : k ∈ Icc (-1:ℝ) 1)
    (R : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (R n)) (hr : ∀ n v, R n v ∈ Icc (-1:ℝ) 1)
    (ht : ∀ᵐ v : ℝ, Tendsto (fun n => R n v) atTop (𝓝 k)) :
    Tendsto (fun n => (∫ v, ∫ r in (0:ℝ)..R n v, jointPdf m v r) / pdf m) atTop (𝓝 k) := by
  have hzero : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let H : ℝ → ℝ := fun v => curve m v 1 - curve m v (-1)
  have hH : Integrable H := by
    apply Integrable.of_integral_ne_zero
    have he : (∫ v, H v) = (1-(-1:ℝ))*pdf m := by
      simp only [H,← integral_jointPdf m _ _ _ hl hu]
      exact average_jointPdf m (-1) 1 hl hu
    rw [he]
    exact mul_ne_zero (by norm_num) (gaussianPDFReal_pos 0 1 m one_ne_zero).ne'
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun n v => curve m v (R n v) - curve m v 0)
    (f := fun v => curve m v k - curve m v 0) H
    (.of_forall fun n => ((measurable_curve m _ (hm n)).sub (measurable_curve m _ measurable_const)).aestronglyMeasurable)
    (by
      apply Eventually.of_forall
      intro n
      filter_upwards with v
      have mo := (curve_strictMonoOn m v).monotoneOn
      rw [Real.norm_eq_abs,abs_le]
      have l₁ := mo hl (hr n v) (hr n v).1
      have l₂ := mo hl hzero hzero.1
      have u₁ := mo (hr n v) hu (hr n v).2
      have u₂ := mo hzero hu hzero.2
      dsimp [H]; constructor <;> linarith)
    hH (ht.mono fun v hv => ((curve_continuous m v).continuousAt.tendsto.comp hv).sub tendsto_const_nhds)
  simp_rw [← integral_jointPdf m _ 0 _ hzero (hr _ _),← integral_jointPdf m _ 0 k hzero hk] at h
  rw [average_jointPdf m 0 k hzero hk,sub_zero] at h
  have hp : pdf m ≠ 0 := (gaussianPDFReal_pos 0 1 m one_ne_zero).ne'
  simpa only [mul_div_cancel_right₀ _ hp] using h.div_const (pdf m)

/-- In particular, agreement on expanding central intervals leaves a vanishing contribution from the tails. -/
theorem average_tendsto_of_central (m k : ℝ) (hk : k ∈ Icc (-1:ℝ) 1)
    (R : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (R n)) (hr : ∀ n v, R n v ∈ Icc (-1:ℝ) 1)
    (central : ∀ (n : ℕ) v, |v| ≤ (n:ℝ) → R n v = k) :
    Tendsto (fun n => (∫ v, ∫ r in (0:ℝ)..R n v, jointPdf m v r) / pdf m) atTop (𝓝 k) := by
  apply average_tendsto m k hk R hm hr
  filter_upwards with v
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |v|] with n hn
  exact (central n v hn).symm

end DRSelection.Gaussian.Plackett
