import GenericML.Prediction
import GenericML.Risk

/-! Confidence intervals for the median split target (Theorem 4.3).
A split can contribute to noncoverage through either its studentized error or
a displacement of its own estimand from the median target. -/
open Finset MeasureTheory Set Filter
namespace GenericML.Confidence
open FiniteSplits
noncomputable section

inductive Side | lower | upper

abbrev median {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) : ℝ :=
  quantile hk x (1/2) (by norm_num) (by norm_num)

structure Experiment (Ω : Type*) (k : ℕ) where
  target : Ω → Fin k → ℝ
  estimate : Ω → Fin k → ℝ
  stderr : Ω → Fin k → ℝ

variable {Ω : Type*} {k : ℕ}

def targetMedian (X : Experiment Ω k) (hk : 0 < k) (ω : Ω) := median hk (X.target ω)
def endpoint (X : Experiment Ω k) (s : Side) (z : ℝ) (ω : Ω) (i : Fin k) := match s with
  | .lower => X.estimate ω i-z*X.stderr ω i
  | .upper => X.estimate ω i+z*X.stderr ω i

def missed (X : Experiment Ω k) (hk : 0 < k) (s : Side) (z : ℝ) (ω : Ω) := match s with
  | .lower => targetMedian X hk ω < median hk (endpoint X s z ω)
  | .upper => median hk (endpoint X s z ω) < targetMedian X hk ω

def covers (X : Experiment Ω k) (hk : 0 < k) (z : ℝ) (ω : Ω) :=
  median hk (endpoint X .lower z ω) ≤ targetMedian X hk ω ∧
    targetMedian X hk ω ≤ median hk (endpoint X .upper z ω)

/-- The lower endpoint uses the reflected statistic. Both events then have
the form of a left-tail comparison. -/
def score (X : Experiment Ω k) (s : Side) (ω : Ω) (i : Fin k) := match s with
  | .lower => -(X.estimate ω i-X.target ω i)/X.stderr ω i
  | .upper => (X.estimate ω i-X.target ω i)/X.stderr ω i

def displaced (X : Experiment Ω k) (hk : 0 < k) (r : ℝ) (ω : Ω) (i : Fin k) :=
  r < |X.target ω i-targetMedian X hk ω|/X.stderr ω i

private theorem fraction_nonneg {P : Fin k → Prop} : 0 ≤ fraction P := by
  classical
  unfold fraction average
  exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg k)

private theorem fraction_mono {P Q : Fin k → Prop} (h : ∀ i, P i → Q i) :
    fraction P ≤ fraction Q := by
  classical
  unfold fraction average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  apply sum_le_sum
  intro i _
  by_cases p : P i
  · simp [p, h i p]
  · by_cases q : Q i <;> simp [p,q]

/-- If the fraction strictly below a cutoff exceeds u, the computed quantile
lies strictly below the cutoff, including when split values tie. -/
theorem quantile_below_of_fraction {x : Fin k → ℝ} (hk : 0 < k) {v u : ℝ}
    (hu : 0 < u) (hu' : u < 1) (many : u < fraction (fun i => x i < v)) :
    quantile hk x u hu hu' < v := by
  by_contra! hv
  have h := fraction_mono (P := fun i => x i < v) (Q := fun i => x i < quantile hk x u hu hu')
    (fun _ hi => lt_of_lt_of_le hi hv)
  exact (not_lt_of_ge (h.trans (quantileRanks hk x u hu hu').1)) many

private theorem halfCount (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) (s : Side) :
    (match s with | .lower => t < median hk x | .upper => median hk x < t) →
    (1/2 : ℝ) ≤ fraction (fun i => match s with | .lower => t < x i | .upper => x i < t) := by
  intro m
  have ranks := quantileRanks hk x (1/2) (by norm_num) (by norm_num)
  cases s with
  | lower =>
    have f := fraction_union (P := fun _ : Fin k => True) (Q := fun i => t < x i)
      (R := fun i => x i < median hk x) (by
        intro i _; by_cases hi : t < x i; exact Or.inl hi
        exact Or.inr (lt_of_le_of_lt (le_of_not_gt hi) m))
    rw [fraction_all hk] at f
    linarith [ranks.1]
  | upper =>
    have f := fraction_union (P := fun _ : Fin k => True) (Q := fun i => x i < t)
      (R := fun i => median hk x < x i) (by
        intro i _; by_cases hi : x i < t; exact Or.inl hi
        exact Or.inr (lt_of_lt_of_le m (le_of_not_gt hi)))
    rw [fraction_all hk] at f
    linarith [ranks.2]

/-- The count is pathwise, so the dependence across sample splits is unrestricted. -/
theorem miss_count (X : Experiment Ω k) (hk : 0 < k) (s : Side) (z r : ℝ)
    (ω : Ω) (pos : ∀ i, 0 < X.stderr ω i) (miss : missed X hk s z ω) :
    1/2 ≤ fraction (fun i => score X s ω i < -z+r) + fraction (displaced X hk r ω) := by
  have hc := halfCount hk (endpoint X s z ω) (targetMedian X hk ω) s miss
  apply hc.trans
  apply fraction_union
  intro i hi
  by_cases h : displaced X hk r ω i
  · exact Or.inr h
  left
  have hb : |X.target ω i-targetMedian X hk ω| ≤ r*X.stderr ω i :=
    (div_le_iff₀ (pos i)).1 (le_of_not_gt h)
  cases s with
  | lower =>
    change targetMedian X hk ω < X.estimate ω i-z*X.stderr ω i at hi
    change -(X.estimate ω i-X.target ω i)/X.stderr ω i < -z+r
    apply (div_lt_iff₀ (pos i)).2
    linarith [le_abs_self (X.target ω i-targetMedian X hk ω)]
  | upper =>
    change X.estimate ω i+z*X.stderr ω i < targetMedian X hk ω at hi
    change (X.estimate ω i-X.target ω i)/X.stderr ω i < -z+r
    apply (div_lt_iff₀ (pos i)).2
    linarith [neg_le_abs (X.target ω i-targetMedian X hk ω)]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Taking a fixed empirical quantile is 1-Lipschitz in the sup norm. -/
theorem continuous_quantile (hk : 0 < k) (b : ℝ) (hb : 0 < b) (hb' : b < 1) :
    Continuous (fun x : Fin k → ℝ => quantile hk x b hb hb') := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  apply abs_sub_le_iff.2
  have bound (a b : Fin k → ℝ) (i : Fin k) : a i-b i ≤ dist a b := by
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist a b i)
  exact ⟨commonQuantileWidth hk y x _ _ _ (bound x y),
    (commonQuantileWidth hk x y _ _ _ (bound y x)).trans_eq (dist_comm y x)⟩

private theorem union_coverage (X : Experiment Ω k) (hk : 0 < k) (z a : ℝ)
    (hs : ∀ s, μ.real {ω | missed X hk s z ω} ≤ a) :
    1-2*a ≤ μ.real {ω | covers X hk z ω} := by
  let C := {ω | covers X hk z ω}
  let L := {ω | missed X hk .lower z ω}
  let U := {ω | missed X hk .upper z ω}
  have hall : (univ : Set Ω) ⊆ C ∪ (L ∪ U) := by
    intro ω _
    by_cases hl : median hk (endpoint X .lower z ω) ≤ targetMedian X hk ω
    · by_cases hu : targetMedian X hk ω ≤ median hk (endpoint X .upper z ω)
      · exact Or.inl ⟨hl, hu⟩
      · exact Or.inr (Or.inr (lt_of_not_ge hu))
    · exact Or.inr (Or.inl (lt_of_not_ge hl))
  have h := measureReal_mono (μ := μ) hall
  rw [measureReal_univ_eq_one] at h
  have l : μ.real L ≤ a := hs .lower
  have u : μ.real U ≤ a := hs .upper
  change 1-2*a ≤ μ.real C
  linarith [measureReal_union_le (μ := μ) C (L ∪ U), measureReal_union_le (μ := μ) L U]

/-- Finite-error statement of part (i), for measurable split events and the
signed single-split tails implied by R1 at the displaced cutoff. -/
theorem doubledCoverage (X : Experiment Ω k) (hk : 0 < k) {z r u g₁ g₃ : ℝ}
    (pos : ∀ ω i, 0 < X.stderr ω i)
    (measS : ∀ s i, MeasurableSet {ω | score X s ω i < -z+r})
    (measB : ∀ i, MeasurableSet {ω | displaced X hk r ω i})
    (r1 : ∀ s, splitProb μ (fun ω i => score X s ω i < -z+r) ≤ u+g₁)
    (r3 : splitProb μ (displaced X hk r) ≤ g₃) :
    1-4*(u+g₁+g₃) ≤ μ.real {ω | covers X hk z ω} := by
  apply le_trans _ (union_coverage μ X hk z (2*(u+g₁+g₃)) ?_)
  · linarith
  intro s
  let D := fun ω => fraction (fun i => score X s ω i < -z+r)
  let E := fun ω => fraction (displaced X hk r ω)
  have iD : Integrable D μ := integrable_fraction μ _ (measS s)
  have iE : Integrable E μ := integrable_fraction μ _ measB
  have h := mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => D ω+E ω) (μ := μ)
    (ae_of_all _ (fun _ => add_nonneg fraction_nonneg fraction_nonneg)) (iD.add iE) (1/2:ℝ)
  rw [integral_add iD iE] at h
  have hm := measureReal_mono (μ := μ) (show {ω | missed X hk s z ω} ⊆ {ω | 1/2 ≤ D ω+E ω}
    from fun ω h => miss_count X hk s z r ω (pos ω) h)
  have hD : (∫ ω,D ω ∂μ) ≤ u+g₁ := r1 s
  have hE : (∫ ω,E ω ∂μ) ≤ g₃ := r3
  linarith

/-- Finite-error statement of part (ii). A positive slack h charges the
exceptional fraction of displaced split targets at most h in probability. -/
theorem concentratedCoverage (X : Experiment Ω k) (hk : 0 < k) {z r u g₁ g₂ h : ℝ}
    (hh : 0 < h) (hb : 0 < 1/2-2*h)
    (pos : ∀ ω i, 0 < X.stderr ω i)
    (measB : ∀ i, MeasurableSet {ω | displaced X hk r ω i})
    (r1 : ∀ s, splitProb μ (fun ω i => score X s ω i < -z+r) ≤ u+g₁)
    (r2 : ∀ s, μ.real {ω | quantile hk (score X s ω) (1/2-2*h) hb (by linarith) < -z+r}
      ≤ splitProb μ (fun ω i => score X s ω i < -z+r)+g₂)
    (r3 : splitProb μ (displaced X hk r) ≤ h^2) :
    1-2*(u+g₁+g₂+h) ≤ μ.real {ω | covers X hk z ω} := by
  apply union_coverage
  intro s
  let E := fun ω => fraction (displaced X hk r ω)
  have hE : (∫ ω,E ω ∂μ) ≤ h^2 := r3
  have mark := mul_meas_ge_le_integral_of_nonneg (f := E) (μ := μ)
    (ae_of_all _ (fun _ => fraction_nonneg)) (integrable_fraction μ _ measB) h
  have exc : μ.real {ω | h ≤ E ω} ≤ h := by
    apply (le_of_mul_le_mul_left _ hh : _ ≤ _)
    nlinarith
  let A := {ω | quantile hk (score X s ω) (1/2-2*h) hb (by linarith) < -z+r}
  have hs : {ω | missed X hk s z ω} ⊆ A ∪ {ω | h ≤ E ω} := by
    intro ω hω
    by_cases bad : h ≤ E ω
    · exact Or.inr bad
    apply Or.inl
    apply quantile_below_of_fraction
    have c := miss_count X hk s z r ω (pos ω) hω
    change 1/2 ≤ _ + E ω at c
    linarith
  have hm := measureReal_mono (μ := μ) hs
  have hA : μ.real A ≤ _ := r2 s
  linarith [measureReal_union_le (μ := μ) A {ω | h ≤ E ω},r1 s]

omit [MeasurableSpace Ω] in
/-- Part (iii) holds for each realization, since the median preserves the
coordinatewise ordering of the lower endpoints, estimates, and upper endpoints. -/
theorem pointInsideWidth (X : Experiment Ω k) (hk : 0 < k) {z : ℝ} (hz : 0 ≤ z)
    (ω : Ω) (pos : ∀ i, 0 ≤ X.stderr ω i) (hc : covers X hk z ω) :
    |targetMedian X hk ω - median hk (X.estimate ω)| ≤
      |median hk (endpoint X .upper z ω)-median hk (endpoint X .lower z ω)| := by
  have mono (x y : Fin k → ℝ) (h : ∀ i, x i ≤ y i) : median hk x ≤ median hk y :=
    sub_nonpos.mp (commonQuantileWidth hk y x (1/2) _ _ (b := 0) (fun i => sub_nonpos.mpr (h i)))
  have l := mono (endpoint X .lower z ω) (X.estimate ω) (fun i => sub_le_self _ (mul_nonneg hz (pos i)))
  have u := mono (X.estimate ω) (endpoint X .upper z ω) (fun i => le_add_of_nonneg_right (mul_nonneg hz (pos i)))
  apply le_trans _ (le_abs_self _)
  apply abs_sub_le_iff.2
  exact ⟨sub_le_sub hc.2 l, sub_le_sub u hc.1⟩

end
end GenericML.Confidence
