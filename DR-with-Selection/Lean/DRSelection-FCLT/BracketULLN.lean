import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith

/-! # A uniform strong law from countably many finite bracket covers

The sampling assumption is imposed on the actual observations. Integrable,
measurable bracket endpoints therefore obey Mathlib's almost-sure strong
law on the common sample space. A single probability-one event suffices
for every accuracy and every member of the possibly uncountable class. -/
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Function
noncomputable section
namespace DRSelection.FCLT.BracketULLN

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- Empirical mean on a path of observed data. -/
noncomputable def average (X : ℕ → Ω → S) (f : S → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, f (X i ω)) / n

omit [MeasurableSpace Ω] [MeasurableSpace S] in
private theorem average_mono (X : ℕ → Ω → S) {f g : S → ℝ}
    (h : ∀ x, f x ≤ g x) (n : ℕ) (ω : Ω) : average X f n ω ≤ average X g n ω :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h (X i ω)) (Nat.cast_nonneg _)

/-- The scalar SLLN for a measured function of the observed data, with
expectation evaluated under the observation law. Pairwise independence
suffices here. -/
theorem endpoint_slln (μ : Measure Ω) (P : Measure S)
    (X : ℕ → Ω → S) (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (law : IdentDistrib (X 0) id μ P)
    (g : S → ℝ) (meas : Measurable g) (integrable : Integrable g P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => average X g n ω) atTop (𝓝 (∫ x, g x ∂P)) := by
  have same := law.comp meas
  have it : Integrable (g ∘ X 0) μ := same.integrable_iff.mpr integrable
  have sl := strong_law_ae_real (fun n => g ∘ X n) it
      (fun i j h => (hindep h).comp meas meas) (fun i => (hiid i).comp meas)
  have mean : (∫ ω, g (X 0 ω) ∂μ) = ∫ x, g x ∂P := same.integral_eq
  simpa only [average, Function.comp_apply, mean] using sl

/-- Shrinking finite pointwise brackets imply a uniform almost-sure law
of large numbers. No measurability of a supremum over the index set is
required for the pathwise conclusion. -/
theorem uniform_strong_law (μ : Measure Ω) (P : Measure S)
    (X : ℕ → Ω → S) (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (law : IdentDistrib (X 0) id μ P)
    (F : T → S → ℝ) (hmF : ∀ t, Measurable (F t))
    (count : ℕ → ℕ) (lo hi : (k : ℕ) → Fin (count k) → S → ℝ)
    (hlo : ∀ k j, Measurable (lo k j) ∧ Integrable (lo k j) P)
    (hhi : ∀ k j, Measurable (hi k j) ∧ Integrable (hi k j) P)
    (cover : ∀ k t, ∃ j, ∀ x, lo k j x ≤ F t x ∧ F t x ≤ hi k j x)
    (width : ℕ → ℝ) (vanish : Tendsto width atTop (𝓝 0))
    (size : ∀ k j, (∫ x, hi k j x - lo k j x ∂P) ≤ width k) :
    (∀ t, Integrable (F t) P) ∧
    ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ t, |average X (F t) n ω - ∫ x, F t x ∂P| < ε := by
  classical
  have iF (t : T) : Integrable (F t) P := by
    obtain ⟨j,b⟩ := cover 0 t
    apply ((hlo 0 j).2.abs.add (hhi 0 j).2.abs).mono' (hmF t).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    change ‖F t x‖ ≤ |lo 0 j x| + |hi 0 j x|
    rw [Real.norm_eq_abs,abs_le]
    obtain ⟨a,b'⟩ := b x
    constructor
    · linarith [neg_abs_le (lo 0 j x), abs_nonneg (hi 0 j x)]
    · linarith [le_abs_self (hi 0 j x), abs_nonneg (lo 0 j x)]
  refine ⟨iF,?_⟩
  have endpoints (g : (k : ℕ) → Fin (count k) → S → ℝ)
      (hg : ∀ k j, Measurable (g k j) ∧ Integrable (g k j) P) :
      ∀ᵐ ω ∂μ, ∀ k j, Tendsto (fun n => average X (g k j) n ω) atTop (𝓝 (∫ x, g k j x ∂P)) := by
    refine ae_all_iff.2 (fun k => ae_all_iff.2 (fun j => ?_))
    exact endpoint_slln μ P X hindep hiid law _ (hg k j).1 (hg k j).2
  filter_upwards [endpoints lo hlo,endpoints hi hhi] with ω hωl hωu
  intro ε hε
  have hhalf : (0 : ℝ) < ε/2 := by linarith
  obtain ⟨k,hk⟩ := (vanish.eventually (gt_mem_nhds hhalf)).exists
  have close (g : (k : ℕ) → Fin (count k) → S → ℝ)
      (hG : ∀ j, Tendsto (fun n => average X (g k j) n ω) atTop (𝓝 (∫ x, g k j x ∂P))) :
      ∀ᶠ n in atTop, ∀ j, |average X (g k j) n ω - ∫ x, g k j x ∂P| < ε/2 := by
    apply Filter.eventually_all.2
    intro j
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 (hG j) _ hhalf)
  filter_upwards [close lo (hωl k),close hi (hωu k)] with n ln un
  intro t
  obtain ⟨j,b⟩ := cover k t
  have lsample := average_mono X (fun x => (b x).1) n ω
  have usample := average_mono X (fun x => (b x).2) n ω
  have lexp := integral_mono (hlo k j).2 (iF t) (fun x => (b x).1)
  have uexp := integral_mono (iF t) (hhi k j).2 (fun x => (b x).2)
  have sz := size k j
  rw [integral_sub (hhi k j).2 (hlo k j).2] at sz
  obtain ⟨ll,lr⟩ := abs_lt.mp (ln j)
  obtain ⟨ul,ur⟩ := abs_lt.mp (un j)
  change width k < ε/2 at hk
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- A squared L² bound supplies the L¹ width needed by the strong law. -/
theorem mean_width_le_of_sq (P : Measure S) [IsProbabilityMeasure P]
    {g : S → ℝ} (gmeas : Measurable g) (gint : Integrable (fun x => g x^2) P)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsq : (∫ x, g x^2 ∂P) ≤ δ^2) :
    (∫ x, g x ∂P) ≤ δ := by
  have lp := (memLp_two_iff_integrable_sq gmeas.aestronglyMeasurable).2 gint
  have positive := variance_nonneg g P
  rw [variance_def' lp] at positive
  change 0 ≤ (∫ x, g x^2 ∂P) - (∫ x, g x ∂P)^2 at positive
  by_contra! h
  nlinarith only [positive,hsq,sq_lt_sq' (by linarith : - (∫ x, g x ∂P) < δ) h]

/-- Existence of a finite L² bracket cover at each positive accuracy is
enough. Each width is the expected square of the difference of the two
endpoints, integrated over the observation law. -/
theorem uniform_strong_law_of_finite_L2_bracketing (μ : Measure Ω) (P : Measure S)
    [IsProbabilityMeasure P] (X : ℕ → Ω → S)
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hiid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (law : IdentDistrib (X 0) id μ P)
    (F : T → S → ℝ) (hmF : ∀ t, Measurable (F t))
    (brackets : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ lo hi : Fin N → S → ℝ,
      (∀ j, Measurable (lo j) ∧ Integrable (lo j) P) ∧
      (∀ j, Measurable (hi j) ∧ Integrable (hi j) P) ∧
      (∀ t, ∃ j, ∀ x, lo j x ≤ F t x ∧ F t x ≤ hi j x) ∧
      (∀ j, Integrable (fun x => (hi j x - lo j x)^2) P ∧
        (∫ x, (hi j x - lo j x)^2 ∂P) ≤ δ^2)) :
    (∀ t, Integrable (F t) P) ∧
    ∀ᵐ ω ∂μ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ t, |average X (F t) n ω - ∫ x, F t x ∂P| < ε := by
  classical
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have covers (k : ℕ) := brackets (δ k) (pos k)
  choose N lo hi lmeas hmeas cover sz using covers
  apply uniform_strong_law μ P X hindep hiid law F hmF N lo hi lmeas hmeas cover δ
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro k j
  exact mean_width_le_of_sq P ((hmeas k j).1.sub (lmeas k j).1) (sz k j).1
    (pos k).le (sz k j).2

end DRSelection.FCLT.BracketULLN
