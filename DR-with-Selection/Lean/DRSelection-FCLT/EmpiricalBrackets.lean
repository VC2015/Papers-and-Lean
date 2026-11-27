import MarkedEmpirical
open ProbabilityTheory MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace DRSelection.Empirical
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem cellProcess_eq (A : Set S) (mark : S → ℝ) (Z : ℕ → Ω → S) (n : ℕ) (w : Ω) :
    cellProcess μ A mark Z n w =
    ((∑ i ∈ Finset.range n, A.indicator mark (Z i w)) -
      n*(∫ s, A.indicator mark s ∂μ)) / Real.sqrt n := by
  simp [cellProcess,centeredCell,partialSum,Finset.sum_sub_distrib]

omit [MeasurableSpace Ω] in
/-- Every subcell, including every possible threshold inside its bracket, is
controlled simultaneously by the observed and expected envelope count. -/
theorem subcell_bound (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBA : B ⊆ A) (mark : S → ℝ) (hm : Measurable mark) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s, |mark s| ≤ M) (Z : ℕ → Ω → S) {n : ℕ} (hn : 0<n) (w : Ω) :
    |cellProcess μ B mark Z n w| ≤
      cellProcess μ A (fun _ => M) Z n w + 2*Real.sqrt n*M*μ.real A := by
  let H := A.indicator (fun _ => M)
  let F := B.indicator mark
  have pt (s : S) : |F s| ≤ H s := by
    by_cases hs : s ∈ B
    · simpa [F,H,hs,hBA hs] using hb s
    · by_cases ha : s ∈ A <;> simp [F,H,hs,ha,hM]
  have hiH : Integrable H μ := (integrable_const M).indicator hA
  have hiF : Integrable F μ := hiH.mono' (hm.indicator hB).aestronglyMeasurable
    (ae_of_all _ pt)
  have abse : |∫ s, F s ∂μ| ≤ ∫ s, H s ∂μ :=
    abs_integral_le_integral_abs.trans (integral_mono hiF.abs hiH pt)
  have abss : |∑ i ∈ Finset.range n, F (Z i w)| ≤ ∑ i ∈ Finset.range n, H (Z i w) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => pt _)
  have he : (∫ s,H s ∂μ) = M*μ.real A := by
    rw [show H = A.indicator (fun _ => M) from rfl,integral_indicator_const _ hA,smul_eq_mul,mul_comm]
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsp := Real.sqrt_pos.mpr hnp
  rw [cellProcess_eq,cellProcess_eq,abs_div,abs_of_pos hsp]
  change |(∑ i ∈ Finset.range n, F (Z i w)) - n*(∫ s,F s ∂μ)| / Real.sqrt n ≤
    ((∑ i ∈ Finset.range n, H (Z i w)) - n*(∫ s,H s ∂μ)) / Real.sqrt n + _
  apply (div_le_iff₀ hsp).2
  rw [add_mul,div_mul_cancel₀ _ hsp.ne']
  have ht := abs_sub (∑ i ∈ Finset.range n, F (Z i w)) (n*(∫ s,F s ∂μ))
  rw [abs_mul,abs_of_pos hnp] at ht
  apply ht.trans
  have hg := add_le_add abss (mul_le_mul_of_nonneg_left abse hnp.le)
  rw [he] at hg ⊢
  apply hg.trans_eq
  linear_combination (-2*M*μ.real A) * Real.sq_sqrt hnp.le

/-- Terminal-grid bound uniform over every measurable subcell. Thus it also
covers the continuum of thresholds between the two ends of every bracket.
Its deterministic drift vanishes when the mesh probability is o(n⁻¹ᐟ²). -/
theorem terminal_grid_probability {ι : Type*} [Fintype ι] (A : ι → Set S)
    (hA : ∀ j, MeasurableSet (A j)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (mark : S → ℝ) (hm : Measurable mark) {M q : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s, |mark s| ≤ M) (hq : 0 ≤ q) (hp : ∀ j, μ.real (A j) ≤ q)
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) {n : ℕ} (hn : 0<n) {ε : ℝ} (hε : 0<ε) :
    P.real {w | ∃ j B, MeasurableSet B ∧ B ⊆ A j ∧
      ε+2*Real.sqrt n*M*q ≤ |cellProcess μ B mark Z n w|} ≤ M^4*(4/n+3*q)/ε^4 := by
  have H := grid_max_probability μ A hA hd (fun _ _ => M) (fun _ => measurable_const) hM
    (fun _ _ => (abs_of_nonneg hM).le) hq hp Z hZ indep law hn hε
  refine (measureReal_mono (μ:=P) ?_).trans H
  rintro w ⟨j,B,hmB,hsub,hw⟩
  refine ⟨j,?_⟩
  have hs := subcell_bound μ (A j) B (hA j) hmB hsub mark hm hM hb Z hn w
  have hdq := mul_le_mul_of_nonneg_left (hp j) (show 0 ≤ 2*Real.sqrt n*M by positivity)
  exact (show ε ≤ cellProcess μ (A j) (fun _ => M) Z n w by linarith).trans (le_abs_self _)

end DRSelection.Empirical
