import GenericML.Confidence
import GenericML.Normal
import GenericML.MedianTests

/-! Specialization of Theorem 4.3 to the normal critical values and the paper's
R1, R2 and R3 assumptions. The sample spaces and split counts may vary with N. -/
open MeasureTheory Set Filter
open scoped Topology
namespace GenericML.Confidence
open FiniteSplits
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

structure Sample (Ω : Type*) [MeasurableSpace Ω] (k : ℕ) extends Experiment Ω k where
  measurable_target : ∀ i, Measurable (fun ω => target ω i)
  measurable_estimate : ∀ i, Measurable (fun ω => estimate ω i)
  measurable_stderr : ∀ i, Measurable (fun ω => stderr ω i)
  positive_stderr : ∀ ω i, 0 < stderr ω i

def criticalValue (α : ℝ) (hα : 0 < α) (hα' : α < 1) : ℝ :=
  -(Normal.exists_cutoff (u := α/2) (by linarith) (by linarith)).choose

theorem critical_spec {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    Normal.cdf (-criticalValue α hα hα') = α/2 ∧ 0 < criticalValue α hα hα' := by
  have eqn := (Normal.exists_cutoff (u := α/2) (by linarith) (by linarith)).choose_spec
  have hz : Normal.cdf (-criticalValue α hα hα') = α/2 := by
    simpa only [criticalValue, neg_neg] using eqn
  refine ⟨hz,?_⟩
  have hx : Normal.cdf (-criticalValue α hα hα') < Normal.cdf 0 := by
    rw [hz, Normal.cdf_zero]; linarith
  linarith [Normal.strictMono_cdf.lt_iff_lt.mp hx]

private theorem measurable_score (X : Sample Ω k) (s : Side) (i : Fin k) :
    Measurable (fun ω => score X.toExperiment s ω i) := by
  cases s with
  | lower => exact ((X.measurable_estimate i).sub (X.measurable_target i)).neg.div (X.measurable_stderr i)
  | upper => exact ((X.measurable_estimate i).sub (X.measurable_target i)).div (X.measurable_stderr i)

private theorem measurable_displaced (X : Sample Ω k) (hk : 0 < k) (r : ℝ) (i : Fin k) :
    MeasurableSet {ω | displaced X.toExperiment hk r ω i} := by
  have hm : Measurable (targetMedian X.toExperiment hk) :=
    (continuous_quantile hk (1/2) (by norm_num) (by norm_num)).measurable.comp
      (measurable_pi_lambda _ X.measurable_target)
  exact measurableSet_lt measurable_const (((X.measurable_target i).sub hm).abs.div (X.measurable_stderr i))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The concentration comparison R2 over the interval of nominal probabilities,
at the lower empirical quantile with rank b. -/
def shiftedR2 (X : Sample Ω k) (hk : 0 < k) (I : Set ℝ) (b : ℝ) (hb : 0<b) (hb' : b<1)
    (e : ℝ) := ∀ s z, Normal.cdf z ∈ I →
      μ.real {ω | quantile hk (score X.toExperiment s ω) b hb hb' < z} ≤
        splitProb μ (fun ω i => score X.toExperiment s ω i < z)+e

private theorem scoreR1 (X : Sample Ω k) (hk : 0 < k) {e : ℝ}
    (r1 : MedianTests.StrictCDFApprox μ Normal.cdf (score X.toExperiment .upper) e)
    (s : Side) (t : ℝ) :
    splitProb μ (fun ω i => score X.toExperiment s ω i < t) ≤ Normal.cdf t+e := by
  let T := score X.toExperiment .upper
  have h := MedianTests.signedR1 μ hk Normal.cdf_neg T (measurable_score X .upper) r1
  cases s with
  | upper => exact h .direct t
  | lower =>
    simpa only [T, score, neg_div, MedianTests.Direction.stat] using h .reflected t

/-- The finite-sample lower bound with the normal critical value. -/
theorem normalDoubledCoverage (X : Sample Ω k) (hk : 0 < k) {α r e₁ e₃ : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hr : 0 ≤ r)
    (r1 : MedianTests.StrictCDFApprox μ Normal.cdf (score X.toExperiment .upper) e₁)
    (r3 : splitProb μ (displaced X.toExperiment hk r) ≤ e₃) :
    1-2*α-4*(r / Real.sqrt (2*Real.pi)+e₁+e₃) ≤
      μ.real {ω | covers X.toExperiment hk (criticalValue α ha ha') ω} := by
  let z := criticalValue α ha ha'
  have h := doubledCoverage μ X.toExperiment hk (z := z) X.positive_stderr
    (fun s i => measurableSet_lt (measurable_score X s i) measurable_const)
    (measurable_displaced X hk r) (fun s => scoreR1 μ X hk r1 s (-z+r)) r3
  have tail := Normal.cdf_add_le (-z) r hr
  have cut : Normal.cdf (-z) = α/2 := (critical_spec ha ha').1
  linarith

/-- Sharper finite-sample lower bound, with the probability slack required
by R2 at the shifted rank. -/
theorem normalSharpCoverage (X : Sample Ω k) (hk : 0 < k) {α r e₁ e₂ e₃ : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hr : 0 ≤ r) (hg : 0 < e₃)
    (hb : 0 < 1/2-2*Real.sqrt e₃) (I : Set ℝ)
    (inside : Normal.cdf (-criticalValue α ha ha'+r) ∈ I)
    (r1 : MedianTests.StrictCDFApprox μ Normal.cdf (score X.toExperiment .upper) e₁)
    (r2 : shiftedR2 μ X hk I (1/2-2*Real.sqrt e₃) hb (by linarith [Real.sqrt_nonneg e₃]) e₂)
    (r3 : splitProb μ (displaced X.toExperiment hk r) ≤ e₃) :
    1-α-2*(r / Real.sqrt (2*Real.pi)+e₁+e₂+Real.sqrt e₃) ≤
      μ.real {ω | covers X.toExperiment hk (criticalValue α ha ha') ω} := by
  let z := criticalValue α ha ha'
  have h := concentratedCoverage μ X.toExperiment hk (z := z) (r := r) (Real.sqrt_pos.2 hg) hb
    X.positive_stderr (measurable_displaced X hk r) (fun s => scoreR1 μ X hk r1 s (-z+r))
    (fun s => r2 s (-z+r) inside) (by rwa [Real.sq_sqrt hg.le])
  have tail := Normal.cdf_add_le (-z) r hr
  have cut : Normal.cdf (-z) = α/2 := (critical_spec ha ha').1
  linarith

/-- Asymptotic Theorem 4.3(i) for triangular arrays of experiments. -/
theorem coverageAsymptotic {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (law : (n : ℕ) → Measure (Ωn n)) [∀ n, IsProbabilityMeasure (law n)]
    {splits : ℕ → ℕ} (hk : ∀ n, 0 < splits n) (X : (n : ℕ) → Sample (Ωn n) (splits n))
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) (r e₁ e₃ : ℕ → ℝ)
    (r0 : Tendsto r atTop (𝓝 0)) (g1 : Tendsto e₁ atTop (𝓝 0))
    (g3 : Tendsto e₃ atTop (𝓝 0)) (hr : ∀ n, 0 ≤ r n)
    (r1 : ∀ n, MedianTests.StrictCDFApprox (law n) Normal.cdf (score (X n).toExperiment .upper) (e₁ n))
    (r3 : ∀ n, splitProb (law n) (displaced (X n).toExperiment (hk n) (r n)) ≤ e₃ n) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n, 1-2*α-err n ≤
      (law n).real {ω | covers (X n).toExperiment (hk n) (criticalValue α ha ha') ω} := by
  refine ⟨fun n => 4*(r n / Real.sqrt (2*Real.pi)+e₁ n+e₃ n),?_,
    fun n => normalDoubledCoverage _ _ _ ha ha' (hr n) (r1 n) (r3 n)⟩
  simpa using (((r0.div_const (Real.sqrt (2*Real.pi))).add g1).add g3).const_mul 4

/-- Asymptotic Theorem 4.3(ii). Membership of the shifted probability in I is
derived from the interior assumption and continuity of the actual normal CDF. -/
theorem coverageAsymptoticSharp {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (law : (n : ℕ) → Measure (Ωn n)) [∀ n, IsProbabilityMeasure (law n)]
    {splits : ℕ → ℕ} (hk : ∀ n, 0 < splits n) (X : (n : ℕ) → Sample (Ωn n) (splits n))
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) (I : Set ℝ) (inside : α/2 ∈ interior I)
    (r e₁ e₂ e₃ : ℕ → ℝ)
    (r0 : Tendsto r atTop (𝓝 0)) (g1 : Tendsto e₁ atTop (𝓝 0))
    (g2 : Tendsto e₂ atTop (𝓝 0)) (g3 : Tendsto e₃ atTop (𝓝 0))
    (hr : ∀ n, 0 ≤ r n) (hg : ∀ n, 0 < e₃ n)
    (r1 : ∀ n, MedianTests.StrictCDFApprox (law n) Normal.cdf (score (X n).toExperiment .upper) (e₁ n))
    (r2 : ∀ n (hb : 0 < 1/2-2*Real.sqrt (e₃ n)),
      shiftedR2 (law n) (X n) (hk n) I (1/2-2*Real.sqrt (e₃ n)) hb
        (by linarith [Real.sqrt_nonneg (e₃ n)]) (e₂ n))
    (r3 : ∀ n, splitProb (law n) (displaced (X n).toExperiment (hk n) (r n)) ≤ e₃ n) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 1-α-err n ≤
      (law n).real {ω | covers (X n).toExperiment (hk n) (criticalValue α ha ha') ω} := by
  let z := criticalValue α ha ha'
  have sq : Tendsto (fun n => Real.sqrt (e₃ n)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).comp g3
  refine ⟨fun n => 2*(r n / Real.sqrt (2*Real.pi)+e₁ n+e₂ n+Real.sqrt (e₃ n)),?_,?_⟩
  · simpa using ((((r0.div_const (Real.sqrt (2*Real.pi))).add g1).add g2).add sq).const_mul 2
  have hb : ∀ᶠ n in atTop, Real.sqrt (e₃ n) < 1/4 := sq.eventually (gt_mem_nhds (by norm_num))
  have hz : Tendsto (fun n => -z+r n) atTop (𝓝 (-z)) := by
    simpa using r0.const_add (-z)
  have hshift : Tendsto (fun n => Normal.cdf (-z+r n)) atTop (𝓝 (α/2)) := by
    rw [← (critical_spec ha ha').1]
    exact (Normal.continuous_cdf.tendsto (-z)).comp hz
  have hI := hshift.eventually (mem_interior_iff_mem_nhds.mp inside)
  filter_upwards [hb,hI] with n hn hin
  have bpos : 0 < 1/2-2*Real.sqrt (e₃ n) := by linarith
  exact normalSharpCoverage _ _ _ ha ha' (hr n) (hg n) bpos I hin (r1 n) (r2 n bpos) (r3 n)

end
end GenericML.Confidence
