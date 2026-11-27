import GenericML.MedianTests
import GenericML.Normal

/-! Theorem 4.1 for the standard-normal split p-values. -/
open MeasureTheory Set
namespace GenericML.MedianTests
open FiniteSplits
noncomputable section

theorem normalReference : Reference Normal.cdf :=
  ⟨Normal.strictMono_cdf, Normal.cdf_nonneg, Normal.cdf_zero, Normal.convexOn_cdf,
    Normal.cdf_neg, fun _ hu hu' => Normal.exists_cutoff hu hu'⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {k : ℕ}

/-- Under a homogeneous null the test uses the same statistic as R1. The
approximation and concentration assumptions are the only distributional input. -/
theorem normalMedianTests (hk : 0<k) (T : Ω → Fin k → ℝ)
    (meas : ∀ i, Measurable (fun ω => T ω i))
    {e : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T e) :
    (∀ α : ℝ, 0<α → α<1 →
      (∀ d, μ.real {ω | 2*pMedian hk Normal.cdf T d ω < α} ≤ α+2*e) ∧
        μ.real {ω | 2*twoSided hk Normal.cdf T ω < α} ≤ α+4*e) ∧
    (∀ u r : ℝ, 0<u → u<1/4 → ConcentrationAt μ hk Normal.cdf T u r →
      (∀ d, μ.real {ω | pMedian hk Normal.cdf T d ω < u} ≤ u+e+r) ∧
        μ.real {ω | twoSided hk Normal.cdf T ω < 2*u} ≤ 2*u+2*(e+r)) :=
  ⟨fun _ hα hα' => adjustedTests μ hk normalReference T meas r1 hα hα',
   fun _ _ hu hu' r2 => unadjustedTests μ hk normalReference T meas r1 r2 hu hu'⟩

private theorem fraction_zero_implies_empty (hk : 0<k) (P : Fin k → Prop) (h : fraction P = 0) :
    ∀ i, ¬ P i := by
  classical
  unfold fraction FiniteSplits.average at h
  have nz : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have sum0 := (div_eq_zero_iff.mp h).resolve_right nz
  have nonneg (i : Fin k) (_ : i ∈ (Finset.univ : Finset (Fin k))) :
      0 ≤ (if P i then (1:ℝ) else 0) := by split <;> norm_num
  intro i hi
  have v := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp sum0 i (Finset.mem_univ i)
  simp [hi] at v

/-- Homogeneity for a uniformly chosen split implies simultaneous homogeneity
for the finitely many coordinates, outside a single data-null set. -/
theorem nullAllSplits (hk : 0<k) (θ : Ω → Fin k → ℝ) (θ₀ : ℝ)
    (meas : ∀ i, Measurable (fun ω => θ ω i))
    (null : splitProb μ (fun ω i => θ ω i ≠ θ₀) = 0) :
    ∀ᵐ ω ∂μ, ∀ i, θ ω i = θ₀ := by
  classical
  let P := fun ω i => θ ω i ≠ θ₀
  have nonneg : 0 ≤ fun ω => fraction (P ω) := by
    intro ω
    unfold fraction FiniteSplits.average
    apply div_nonneg _ (Nat.cast_nonneg k)
    apply Finset.sum_nonneg
    intro i _
    split <;> norm_num
  have it := integrable_fraction μ P (fun i => (measurableSet_eq_fun (meas i) measurable_const).compl)
  have h := (integral_eq_zero_iff_of_nonneg nonneg it).mp null
  filter_upwards [h] with ω hω
  intro i
  exact not_not.mp (fraction_zero_implies_empty hk (P ω) hω i)

/-- Explicit bridge from the centered studentized estimation error used in R1
and R2 to the studentized statistic computed by the test at the null value. -/
theorem nullStudentization (hk : 0<k) (est θ se : Ω → Fin k → ℝ) (θ₀ : ℝ)
    (meas : ∀ i, Measurable (fun ω => θ ω i))
    (null : splitProb μ (fun ω i => θ ω i ≠ θ₀) = 0) :
    (fun ω i => (est ω i - θ₀) / se ω i) =ᵐ[μ] (fun ω i => (est ω i - θ ω i) / se ω i) := by
  filter_upwards [nullAllSplits μ hk θ θ₀ meas null] with ω h
  funext i
  rw [h i]

omit [MeasurableSpace Ω] in
/-- The lower and upper p-values can be computed from Φ(T) and 1−Φ(T). -/
theorem reflectedPFormula (hk : 0<k) (T : Ω → Fin k → ℝ) (ω : Ω) :
    pMedian hk Normal.cdf T .reflected ω = median hk (fun i => 1-Normal.cdf (T ω i)) := by
  unfold pMedian
  congr 1
  funext i
  exact Normal.cdf_neg _

/-- Complete test written in terms of the estimator, its split-dependent target
and its standard error. Every rejection probability concerns the actual
null-centered test. R1 and R2 concern the estimation error about its own target. -/
theorem normalMedianTestsUnderNull (hk : 0<k) (est θ se : Ω → Fin k → ℝ) (θ₀ : ℝ)
    (measθ : ∀ i, Measurable (fun ω => θ ω i))
    (null : splitProb μ (fun ω i => θ ω i ≠ θ₀) = 0)
    (T T₀ : Ω → Fin k → ℝ)
    (hT : T = fun ω i => (est ω i-θ ω i)/se ω i)
    (hT₀ : T₀ = fun ω i => (est ω i-θ₀)/se ω i)
    (measT : ∀ i, Measurable (fun ω => T ω i))
    {e : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T e) :
    (∀ α : ℝ, 0<α → α<1 →
      (∀ d, μ.real {ω | 2*pMedian hk Normal.cdf T₀ d ω < α} ≤ α+2*e) ∧
        μ.real {ω | 2*twoSided hk Normal.cdf T₀ ω < α} ≤ α+4*e) ∧
    (∀ u r : ℝ, 0<u → u<1/4 → ConcentrationAt μ hk Normal.cdf T u r →
      (∀ d, μ.real {ω | pMedian hk Normal.cdf T₀ d ω < u} ≤ u+e+r) ∧
        μ.real {ω | twoSided hk Normal.cdf T₀ ω < 2*u} ≤ 2*u+2*(e+r)) := by
  have ae : T₀ =ᵐ[μ] T := by rw [hT₀,hT]; exact nullStudentization μ hk est θ se θ₀ measθ null
  have repl (d : Direction) (ω : Ω) (h : T₀ ω = T ω) :
      pMedian hk Normal.cdf T₀ d ω = pMedian hk Normal.cdf T d ω := by
    cases d <;> simp only [pMedian, Direction.stat, h]
  have repl₂ (ω : Ω) (h : T₀ ω = T ω) :
      twoSided hk Normal.cdf T₀ ω = twoSided hk Normal.cdf T ω := by
    simp only [twoSided, repl _ ω h]
  have swap (f g : Ω → ℝ) (h : ∀ ω, T₀ ω = T ω → f ω = g ω) (u : ℝ) :
      μ.real {ω | f ω < u} = μ.real {ω | g ω < u} := by
    apply measureReal_congr
    filter_upwards [ae] with ω hω
    change (f ω < u) = (g ω < u)
    rw [h ω hω]
  have tests := normalMedianTests μ hk T measT r1
  constructor
  · intro α pos small
    obtain ⟨dir,both⟩ := tests.1 α pos small
    constructor
    · intro d
      rw [swap _ _ (fun ω h => congrArg (2*·) (repl d ω h)) α]
      exact dir d
    · rw [swap _ _ (fun ω h => congrArg (2*·) (repl₂ ω h)) α]
      exact both
  · intro u r pos small r2
    obtain ⟨dir,both⟩ := tests.2 u r pos small r2
    constructor
    · intro d
      rw [swap _ _ (repl d) u]
      exact dir d
    · rw [swap _ _ repl₂ (2*u)]
      exact both

end
end GenericML.MedianTests
