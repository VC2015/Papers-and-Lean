import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact least-squares score, statistic perturbations, and passage from regular
training samples to the joint law in Appendix D. -/
open MeasureTheory Set Finset
namespace GenericML.GaussianOLS
noncomputable section

/-- The evaluation-sample normal equation eliminates the fitted residual term.
For Euclidean data take row i to be the functional b ↦ ⟨xᵢ,b⟩. -/
theorem scoreLinearization {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (x : ι → E) (row : ι → E →ₗ[ℝ] ℝ) (y : ι → ℝ) (b bhat : E)
    (normal : ∑ i, (y i - row i bhat) • x i = 0) :
    ∑ i, row i (bhat-b) • x i = ∑ i, (y i-row i b) • x i := by
  have split (i : ι) : (y i-row i b) • x i =
      (y i-row i bhat) • x i + row i (bhat-b) • x i := by
    rw [← add_smul, map_sub]
    congr 1
    ring
  simp_rw [split]
  rw [sum_add_distrib,normal,zero_add]

/-- Apply the inverse of the empirical Gram action to the centered score. Every
factor of n is visible when this is divided by √n: the Gram in this lemma is
the sum, not the mean, of the design outer products. -/
theorem coefficientLinearization {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (x : ι → E) (row : ι → E →ₗ[ℝ] ℝ) (y : ι → ℝ) (b bhat : E)
    (gram : E ≃ₗ[ℝ] E) (action : ∀ v, gram v = ∑ i, row i v • x i)
    (normal : ∑ i, (y i - row i bhat) • x i = 0) :
    bhat - b = gram.symm (∑ i, (y i-row i b) • x i) := by
  apply gram.injective
  rw [gram.apply_symm_apply,action,scoreLinearization x row y b bhat normal]

section Probabilities
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem prob_subset_union {A B C : Set Ω} (h : A ⊆ B ∪ C) :
    μ.real A ≤ μ.real B + μ.real C :=
  (measureReal_mono h).trans (measureReal_union_le _ _)

/-- Quantitative Slutsky bound for a matrix times a tight score.
The operator error and score may be dependent. -/
theorem multiplierPerturbation {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : Ω → E →L[ℝ] F) (z : Ω → E) (r R : ℝ) (hr : 0 ≤ r) :
    μ.real {ω | r*R < ‖(A ω) (z ω)-(B ω) (z ω)‖} ≤
      μ.real {ω | r < ‖A ω-B ω‖} + μ.real {ω | R < ‖z ω‖} := by
  apply prob_subset_union μ
  intro ω bad
  change r*R < ‖(A ω) (z ω)-(B ω) (z ω)‖ at bad
  by_cases h : r < ‖A ω-B ω‖
  · exact Or.inl h
  · right
    by_contra! h'
    have h'' : ‖z ω‖ ≤ R := le_of_not_gt h'
    have := (A ω-B ω).le_opNorm (z ω)
    change ‖(A ω) (z ω)-(B ω) (z ω)‖ ≤ _ at this
    exact (not_lt_of_ge (this.trans (mul_le_mul (le_of_not_gt h) h'' (norm_nonneg _) hr))) bad

/-- An endpoint miss can occur on the coupling error event. For a strict
radius, the true statistic must otherwise be in the open parallel set. -/
theorem parallelSetTransfer {E : Type*} [PseudoMetricSpace E]
    (T Z : Ω → E) (R : Set E) (r : ℝ)
    (p pInner pOuter err shell : ℝ)
    (hl : pInner ≤ μ.real (Z ⁻¹' (Metric.thickening r Rᶜ)ᶜ)+err)
    (hu : μ.real (Z ⁻¹' Metric.thickening r R) ≤ pOuter+err)
    (inner : p-pInner ≤ shell) (outer : pOuter-p ≤ shell) :
    |μ.real (T ⁻¹' R)-p| ≤ err + shell + μ.real {ω | r ≤ dist (Z ω) (T ω)} := by
  let bad := {ω | r ≤ dist (Z ω) (T ω)}
  have upper : T ⁻¹' R ⊆ Z ⁻¹' Metric.thickening r R ∪ bad := by
    intro ω hx
    by_cases h : r ≤ dist (Z ω) (T ω)
    · exact Or.inr h
    · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨T ω, hx, lt_of_not_ge h⟩)
  have lower : Z ⁻¹' (Metric.thickening r Rᶜ)ᶜ ⊆ T ⁻¹' R ∪ bad := by
    intro ω hx
    by_cases h : r ≤ dist (Z ω) (T ω)
    · exact Or.inr h
    · left
      by_contra missed
      exact hx (Metric.mem_thickening_iff.mpr ⟨T ω, missed, lt_of_not_ge h⟩)
  rw [abs_le]
  constructor <;> linarith [prob_subset_union μ lower, prob_subset_union μ upper]

/-- For every event, integrate its probability over training. A regular-sample
error e and a bad-training probability γ give an unconditional error e+γ. -/
theorem mixRegularRows (K : Ω → ℝ) (g e : ℝ) (reg : Set Ω) (hm : MeasurableSet reg)
    (intK : Integrable K μ) (he : 0 ≤ e) (range : ∀ ω, K ω ∈ Set.Icc 0 1)
    (hg : g ∈ Set.Icc 0 1) (good : ∀ ω ∈ reg, |K ω-g| ≤ e) :
    |(∫ ω, K ω ∂μ)-g| ≤ e + μ.real regᶜ := by
  classical
  let bad := regᶜ.indicator (fun _ : Ω => (1:ℝ))
  have ibad : Integrable bad μ := (integrable_const (1:ℝ)).indicator hm.compl
  have bmean : (∫ ω, bad ω ∂μ) = μ.real regᶜ := by
    simp [bad, integral_indicator hm.compl, smul_eq_mul]
  have each (ω : Ω) : |K ω-g| ≤ e+bad ω := by
    by_cases h : ω ∈ reg
    · simpa [bad,h] using good ω h
    · have b : bad ω = 1 := by simp [bad,h]
      rw [b,abs_le]; constructor <;> linarith [(range ω).1,(range ω).2,hg.1,hg.2]
  have intdiff := intK.sub (integrable_const g)
  have i := integral_mono intdiff.abs ((integrable_const e).add ibad) each
  simp only [Pi.add_apply, Pi.abs_apply, Pi.sub_apply] at i
  rw [integral_add (integrable_const e) ibad, bmean] at i
  have absint := norm_integral_le_integral_norm (μ := μ) (fun ω => K ω-g)
  simp only [Real.norm_eq_abs,integral_sub intK (integrable_const g)] at absint
  simpa using (absint.trans i)

/-- A conditional discrepancy threshold can only be exceeded outside the
regular training event. The conclusion is uniform in the test set. -/
theorem conditionalRowFailure {C : Type*} (K : Ω → C → ℝ) (g : C → ℝ)
    (reg : Set Ω) (e : ℝ) (good : ∀ ω ∈ reg, ∀ R, |K ω R-g R| ≤ e) :
    μ.real {ω | ∃ R, e < |K ω R-g R|} ≤ μ.real regᶜ := by
  refine measureReal_mono ?_
  rintro ω ⟨R,bad⟩ h
  exact (not_lt_of_ge (good ω h R)) bad

end Probabilities
end
end GenericML.GaussianOLS
