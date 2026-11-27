import GenericML.NormalMedianTests

/-! Unit calibration for arithmetic means of stable split p-values. Probability
averages first over a uniform split conditional on the data and then over the
data. A bound on the marginal split distribution, together with proximity to
the arithmetic mean, transfers to the unadjusted pooled p-value. -/
open MeasureTheory Set Finset Filter
open scoped Topology
namespace GenericML.MeanPValueStability
open FiniteSplits MedianTests
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {k : ℕ}

private theorem meanMeasurable (p : Ω → Fin k → ℝ) (m : ∀ i,Measurable (fun ω => p ω i)) :
    Measurable (fun ω => average (p ω)) :=
  (Finset.measurable_sum _ (fun i _ => m i)).div_const _

omit [IsProbabilityMeasure μ] in
private theorem liftEvent (hk : 0<k) {S : Set Ω} (m : MeasurableSet S) :
    splitProb μ (fun ω (_ : Fin k) => ω∈S) = μ.real S := by
  classical
  have point (ω : Ω) : fraction (fun _ : Fin k => ω∈S) = S.indicator (fun _ => (1:ℝ)) ω := by
    by_cases h : ω∈S <;> simp [fraction,FiniteSplits.average,Set.indicator_apply,h,hk.ne']
  simpa only [splitProb,point] using (integral_indicator_one (μ:=μ) m)

private theorem splitUnion {R P Q : Ω → Fin k → Prop}
    (mr : ∀ i,MeasurableSet {ω | R ω i}) (mp : ∀ i,MeasurableSet {ω | P ω i})
    (mq : ∀ i,MeasurableSet {ω | Q ω i}) (incl : ∀ ω i,R ω i → P ω i ∨ Q ω i) :
    splitProb μ R ≤ splitProb μ P+splitProb μ Q := by
  unfold splitProb
  rw [← integral_add (integrable_fraction μ _ mp) (integrable_fraction μ _ mq)]
  apply integral_mono (integrable_fraction μ _ mr)
    ((integrable_fraction μ _ mp).add (integrable_fraction μ _ mq))
  exact fun ω => fraction_union (incl ω)

/-- When the data-level mean falls below α, a random split either falls below
α+η or differs from the mean by more than η. Only stability in probability
under the joint data-and-split law is needed. -/
theorem meanStableSize (hk : 0<k) (p : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => p ω i)) {α η δ γ : ℝ}
    (marginal : splitProb μ (fun ω i => p ω i < α+η) ≤ α+η+γ)
    (stable : splitProb μ (fun ω i => η < |p ω i-average (p ω)|) ≤ δ) :
    μ.real {ω | average (p ω) < α} ≤ α+η+δ+γ := by
  have mm := meanMeasurable p m
  have event := measurableSet_lt mm (measurable_const (a:=α))
  rw [← liftEvent μ hk event]
  have h := splitUnion μ (fun _ => event) (fun i => measurableSet_lt (m i) (measurable_const (a:=α+η)))
    (fun i => measurableSet_lt measurable_const (continuous_abs.measurable.comp ((m i).sub mm)))
    (fun ω i (h : average (p ω)<α) => by
      by_cases bad : η < |p ω i-average (p ω)|
      · exact Or.inr bad
      · exact Or.inl (by linarith [(abs_le.mp (le_of_not_gt bad)).2]))
  exact (h.trans (add_le_add marginal stable)).trans_eq (by ring)

/-- The same finite-error transfer for the convention that rejects at equality.
Its marginal input uses the corresponding closed lower tail. -/
theorem meanStableSizeLE (hk : 0<k) (p : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => p ω i)) {α η δ γ : ℝ}
    (marginal : splitProb μ (fun ω i => p ω i ≤ α+η) ≤ α+η+γ)
    (stable : splitProb μ (fun ω i => η < |p ω i-average (p ω)|) ≤ δ) :
    μ.real {ω | average (p ω) ≤ α} ≤ α+η+δ+γ := by
  have mm := meanMeasurable p m
  have event := measurableSet_le mm (measurable_const (a:=α))
  rw [← liftEvent μ hk event]
  have h := splitUnion μ (fun _ => event) (fun i => measurableSet_le (m i) (measurable_const (a:=α+η)))
    (fun i => measurableSet_lt measurable_const (continuous_abs.measurable.comp ((m i).sub mm)))
    (fun ω i (h : average (p ω)≤α) => by
      by_cases bad : η < |p ω i-average (p ω)|
      · exact Or.inr bad
      · exact Or.inl (by linarith [(abs_le.mp (le_of_not_gt bad)).2]))
  exact (h.trans (add_le_add marginal stable)).trans_eq (by ring)

def directional (d : Direction) (T : Ω → Fin k → ℝ) (ω : Ω) (i : Fin k) :=
  Normal.cdf (d.stat T ω i)
def bonferroni (T : Ω → Fin k → ℝ) (ω : Ω) (i : Fin k) :=
  2*min (directional .direct T ω i) (directional .reflected T ω i)

theorem measDirectional (d : Direction) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) (i : Fin k) :
    Measurable (fun ω => directional d T ω i) :=
  Normal.continuous_cdf.measurable.comp (d.measurable_stat T m i)

theorem measBonferroni (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) (i : Fin k) :
    Measurable (fun ω => bonferroni T ω i) :=
  measurable_const.mul ((measDirectional .direct T m i).min (measDirectional .reflected T m i))

/-- R1 bounds the marginal p-value for a random split in either direction.
The sign reversal uses the symmetry of the normal reference law. -/
theorem splitDirectionalR1 (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    (d : Direction) {u : ℝ} (hu : 0<u) (hu' : u<1) :
    splitProb μ (fun ω i => directional d T ω i<u) ≤ u+γ := by
  obtain ⟨z,hz⟩ := Normal.exists_cutoff hu hu'
  have test (ω i) : directional d T ω i<u ↔ d.stat T ω i<z :=
    hz ▸ Normal.strictMono_cdf.lt_iff_lt
  simp only [test]
  simpa only [hz] using signedR1 μ hk Normal.cdf_neg T m r1 d z

/-- The two-sided p-value within one random split has type-I error at most
u+2γ under R1. There is one approximation error for each tail. -/
theorem splitBonferroniR1 (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    {u : ℝ} (hu : 0<u) (hu' : u<2) :
    splitProb μ (fun ω i => bonferroni T ω i<u) ≤ u+2*γ := by
  have h := splitUnion μ (fun i => measurableSet_lt (measBonferroni T m i) measurable_const)
    (fun i => measurableSet_lt (measDirectional .direct T m i) (measurable_const (a:=u/2)))
    (fun i => measurableSet_lt (measDirectional .reflected T m i) (measurable_const (a:=u/2)))
    (fun ω i (bad : bonferroni T ω i<u) => by
      exact min_lt_iff.mp (show min (directional .direct T ω i) (directional .reflected T ω i)<u/2 by
        unfold bonferroni at bad; linarith))
  have left := splitDirectionalR1 μ hk T m r1 .direct (u:=u/2) (by linarith) (by linarith)
  have right := splitDirectionalR1 μ hk T m r1 .reflected (u:=u/2) (by linarith) (by linarith)
  linarith

private theorem splitMono {P Q : Ω → Fin k → Prop} (mp : ∀ i,MeasurableSet {ω | P ω i})
    (mq : ∀ i,MeasurableSet {ω | Q ω i}) (incl : ∀ ω i,P ω i → Q ω i) :
    splitProb μ P ≤ splitProb μ Q := by
  classical
  apply integral_mono (integrable_fraction μ _ mp) (integrable_fraction μ _ mq)
  intro ω
  unfold fraction FiniteSplits.average
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  apply sum_le_sum
  intro i _
  by_cases h : P ω i
  · simp [h,incl ω i h]
  · simp [h]; split <;> norm_num

private theorem splitLeOne (hk : 0<k) {P : Ω → Fin k → Prop} (mp : ∀ i,MeasurableSet {ω | P ω i}) :
    splitProb μ P ≤ 1 := by
  have h := splitMono μ mp (Q:=fun _ _ => True) (fun _ => MeasurableSet.univ) (fun _ _ _ => trivial)
  simpa only [splitProb, fraction_all hk, integral_const,measureReal_univ_eq_one,one_smul] using h

/-- Proposition I.2(ii) with the manuscript's open unit interval of marginal
thresholds. When α+η is at least one the bound follows from total mass. -/
theorem rawMeanUnitSize (hk : 0<k) (p : Ω → Fin k → ℝ) (m : ∀ i,Measurable (fun ω => p ω i))
    {α η δ γ : ℝ} (hα : 0<α) (hη : 0≤η) (hγ : 0≤γ)
    (marginal : ∀ u,0<u → u<1 → splitProb μ (fun ω i => p ω i ≤ u) ≤ u+γ)
    (stable : splitProb μ (fun ω i => η < |p ω i-average (p ω)|) ≤ δ) :
    μ.real {ω | average (p ω) ≤ α} ≤ α+η+δ+γ := by
  apply meanStableSizeLE μ hk p m _ stable
  by_cases h : α+η<1
  · exact marginal _ (by linarith) h
  · exact (splitLeOne μ hk (fun i => measurableSet_le (m i) (measurable_const (a:=α+η)))).trans (by linarith)

/-- Strict marginal bounds for 0<v<1 also control the closed distribution
function at every 0≤u≤1. Enlarging u before taking a limit retains atoms. -/
theorem splitClosedOfStrict (hk : 0<k) (p : Ω → Fin k → ℝ) (m : ∀ i,Measurable (fun ω => p ω i))
    {γ : ℝ} (ge : 0≤γ) (margin : ∀ v,0<v → v<1 → splitProb μ (fun ω i => p ω i < v) ≤ v+γ)
    {u : ℝ} (hu : 0≤u) : splitProb μ (fun ω i => p ω i ≤ u) ≤ u+γ := by
  by_cases inside : u<1
  · apply le_of_forall_pos_le_add
    intro ε hε
    let h := min ε ((1-u)/2)
    have hp : 0<h := lt_min hε (by linarith)
    have hε' : h ≤ ε := min_le_left _ _
    have h1 : h ≤ (1-u)/2 := min_le_right _ _
    have cmp := splitMono μ (fun i => measurableSet_le (m i) (measurable_const (a:=u)))
      (fun i => measurableSet_lt (m i) (measurable_const (a:=u+h)))
      (fun ω i ht => by change p ω i<u+h; linarith)
    linarith [margin (u+h) (by linarith) (by linarith)]
  · exact (splitLeOne μ hk (fun i => measurableSet_le (m i) measurable_const)).trans (by linarith)

theorem splitDirectionalR1LE (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    (d : Direction) {u : ℝ} (hu : 0≤u) :
    splitProb μ (fun ω i => directional d T ω i≤u) ≤ u+γ :=
  splitClosedOfStrict μ hk _ (measDirectional d T m) ((abs_nonneg _).trans (r1 0))
    (fun _ h h' => splitDirectionalR1 μ hk T m r1 d h h') hu

theorem splitBonferroniR1LE (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    {u : ℝ} (hu : 0≤u) :
    splitProb μ (fun ω i => bonferroni T ω i≤u) ≤ u+2*γ :=
  splitClosedOfStrict μ hk _ (measBonferroni T m) (by linarith [(abs_nonneg _).trans (r1 0)])
    (fun _ h h' => splitBonferroniR1 μ hk T m r1 h (by linarith)) hu

theorem directionalMeanR1 (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ α η δ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    (d : Direction) (hu : 0<α+η) (hu' : α+η<1)
    (stable : splitProb μ (fun ω i => η < |directional d T ω i-average (directional d T ω)|) ≤ δ) :
    μ.real {ω | average (directional d T ω)<α} ≤ α+η+δ+γ :=
  meanStableSize μ hk _ (measDirectional d T m) (splitDirectionalR1 μ hk T m r1 d hu hu') stable

/-- Pooling the already two-sided p-values needs one comparison to the mean.
R1 contributes 2γ and instability contributes η+δ. -/
theorem bonferroniMeanR1 (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ α η δ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    (hu : 0<α+η) (hu' : α+η<2)
    (stable : splitProb μ (fun ω i => η < |bonferroni T ω i-average (bonferroni T ω)|) ≤ δ) :
    μ.real {ω | average (bonferroni T ω)<α} ≤ α+η+δ+2*γ :=
  meanStableSize μ hk _ (measBonferroni T m) (splitBonferroniR1 μ hk T m r1 hu hu') stable

/-- Closed-tail form of the unadjusted two-sided mean bound for the manuscript's
rejection convention. No continuity of the observed test statistic is needed. -/
theorem bonferroniMeanR1LE (hk : 0<k) (T : Ω → Fin k → ℝ)
    (m : ∀ i,Measurable (fun ω => T ω i)) {γ α η δ : ℝ} (r1 : StrictCDFApprox μ Normal.cdf T γ)
    (hu : 0≤α+η)
    (stable : splitProb μ (fun ω i => η < |bonferroni T ω i-average (bonferroni T ω)|) ≤ δ) :
    μ.real {ω | average (bonferroni T ω)≤α} ≤ α+η+δ+2*γ :=
  meanStableSizeLE μ hk _ (measBonferroni T m) (splitBonferroniR1LE μ hk T m r1 hu) stable

end
end GenericML.MeanPValueStability
