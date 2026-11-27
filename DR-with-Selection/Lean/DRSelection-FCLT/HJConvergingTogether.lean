import HJPortmanteau

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace DRSelection.OuterWeak

/-- Continuous tests preserve asymptotic equivalence in outer probability
when the reference sequence converges in Hoffmann–Jørgensen's sense. -/
theorem hj_continuous_test_close
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ωn n)) (X Y : ∀ n, Ωn n → E)
    (μ : ProbabilityMeasure E)
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun n => upper (P n) (fun w => g (X n w))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E))))
    (hclose : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => (P n : Measure (Ωn n)) {w | δ ≤ dist (X n w) (Y n w)}) atTop (𝓝 0))
    (f : E → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (P n : Measure (Ωn n)) {w | ε ≤ |f (Y n w) - f (X n w)|})
      atTop (𝓝 0) := by
  obtain ⟨r, F, hrpos, hF, hzero, hosc⟩ := closed_oscillation_sets μ hf ε hε
  let bad := fun n => (P n : Measure (Ωn n)) {w | ε ≤ |f (Y n w) - f (X n w)|}
  have step (k : ℕ) : atTop.limsup bad ≤ (μ : Measure E) (F k) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro t ht _
    have he := (hclose (r k) (hrpos k)).eventually_le_const (ENNReal.coe_pos.mpr ht)
    have hnear : bad ≤ᶠ[atTop] fun n =>
        (P n : Measure (Ωn n)) ((X n) ⁻¹' F k) + t := by
      filter_upwards [he] with n hn
      have hsub : {w | ε ≤ |f (Y n w) - f (X n w)|} ⊆
          (X n) ⁻¹' F k ∪ {w | r k ≤ dist (X n w) (Y n w)} := by
        intro w hw
        by_cases hd : r k ≤ dist (X n w) (Y n w)
        · exact Or.inr hd
        · exact Or.inl (hosc k (X n w) (Y n w) (le_of_not_ge hd) hw)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left hn _))
    refine (limsup_le_limsup hnear).trans ?_
    rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact add_le_add_right (hj_limsup_closed P X μ hweak (hF k)) _
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  exact (le_iInf step).trans hzero.le

private theorem upper_shift_le {O : Type*} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (f g d : O → ℝ) (M : ℝ) (hf : ∀ x, -M ≤ f x) (hg : ∀ x, g x ≤ M)
    (md : Measurable d) (id : Integrable d P) (h : ∀ x, f x ≤ g x + d x) :
    upper P f ≤ upper P g + ∫ x, d x ∂P := by
  by_contra! hbad
  have hn : {a | ∃ q : O → ℝ, Measurable q ∧ Integrable q P ∧ (∀ w, g w ≤ q w) ∧
      (∫ w, q w ∂P) = a}.Nonempty := ⟨_,fun _ => M,measurable_const,integrable_const _,hg,rfl⟩
  obtain ⟨_,⟨q,mq,iq,maj,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn
    (show upper P g < upper P f - ∫ x, d x ∂P by linarith)
  have hb : BddBelow {a | ∃ q : O → ℝ, Measurable q ∧ Integrable q P ∧ (∀ w, f w ≤ q w) ∧
      (∫ w, q w ∂P) = a} := by
    refine ⟨∫ _ : O, -M ∂P,?_⟩
    rintro _ ⟨v,_,iv,hv,rfl⟩
    exact integral_mono (integrable_const _) iv (fun w => (hf w).trans (hv w))
  have hu : upper P f ≤ ∫ x, q x+d x ∂P := csInf_le hb
    ⟨fun x => q x+d x,mq.add md,iq.add id,fun w => (h w).trans (add_le_add_right (maj w) _),rfl⟩
  rw [integral_add iq id] at hu
  linarith

/-- Two bounded, possibly nonmeasurable variables have close upper
expectations when their difference is small outside a small outer event. -/
theorem upper_difference_bound {O : Type*} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (f g : O → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε) :
    |upper P f - upper P g| ≤ ε + P.real {w | ε ≤ |f w-g w|}*(2*M) := by
  let A := {w | ε ≤ |f w-g w|}
  let B := toMeasurable P A
  let d := fun w => ε + B.indicator (fun _ => 2*M) w
  have mB := measurableSet_toMeasurable P A
  have md : Measurable d := measurable_const.add (measurable_const.indicator mB)
  have id : Integrable d P := (integrable_const _).add ((integrable_const _).indicator mB)
  have ctrl (w) : |f w-g w| ≤ d w := by
    by_cases hw : w ∈ B
    · simp only [d,indicator_of_mem hw]
      linarith [abs_sub (f w) (g w),hf w,hg w]
    · have ha : w ∉ A := fun h => hw (subset_toMeasurable _ _ h)
      simpa only [d,indicator_of_not_mem hw,add_zero] using (lt_of_not_ge ha).le
  have hu := upper_shift_le P f g d M (fun x => (abs_le.mp (hf x)).1) (fun x => (abs_le.mp (hg x)).2)
    md id (fun x => by linarith [(abs_le.mp (ctrl x)).2])
  have hl := upper_shift_le P g f d M (fun x => (abs_le.mp (hg x)).1) (fun x => (abs_le.mp (hf x)).2)
    md id (fun x => by linarith [(abs_le.mp (ctrl x)).1])
  have hd : (∫ x, d x ∂P) = ε + P.real A * (2*M) := by
    simp only [d, integral_add (integrable_const ε) ((integrable_const _).indicator mB),
      integral_const, measureReal_univ_eq_one, one_smul, integral_indicator_const _ mB,
      smul_eq_mul,B,measureReal_def,measure_toMeasurable,measure_univ,ENNReal.toReal_one,one_mul]
  rw [hd] at hu hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Asymptotically equivalent inputs have the same Hoffmann–Jørgensen limit,
with no measurability imposed on either approximating sequence. -/
theorem hj_converging_together {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ω n)) (X Y : ∀ n, Ω n → E) (μ : ProbabilityMeasure E)
    (hj : ∀ g : E →ᵇ ℝ, Tendsto (fun n => upper (P n) (fun w => g (X n w))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E))))
    (close : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P n : Measure (Ω n))
      {w | δ ≤ dist (X n w) (Y n w)}) atTop (𝓝 0))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => upper (P n) (fun w => f (Y n w))) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) ∧
    Tendsto (fun n => lower (P n) (fun w => f (Y n w))) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  have pos (g : E →ᵇ ℝ) : Tendsto (fun n => upper (P n) (fun w => g (Y n w))) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure E))) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have e : 0 < η/4 := by linarith
    have osc := hj_continuous_test_close P X Y μ hj close g g.continuous (η/4) e
    let A := fun n => {w | η/4 ≤ |g (Y n w)-g (X n w)|}
    have rem : Tendsto (fun n => (P n : Measure (Ω n)).real (A n)*(2*‖g‖)) atTop (𝓝 0) := by
      simpa [A,Function.comp_def,measureReal_def] using
        ((ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp osc).mul_const (2*‖g‖)
    filter_upwards [rem.eventually_lt_const e,Metric.tendsto_nhds.mp (hj g) (η/4) e] with n hn hg
    have h := upper_difference_bound (P n : Measure (Ω n)) (fun w => g (Y n w)) (fun w => g (X n w)) ‖g‖
      (fun w => g.norm_coe_le_norm _) (fun w => g.norm_coe_le_norm _) (η/4) e.le
    have tri := dist_triangle (upper (P n) (fun w => g (Y n w))) (upper (P n) (fun w => g (X n w)))
      (∫ x, g x ∂(μ : Measure E))
    rw [Real.dist_eq (upper (P n) (fun w => g (Y n w))) (upper (P n) (fun w => g (X n w)))] at tri
    dsimp [A] at hn
    linarith
  refine ⟨pos f,?_⟩
  simpa only [lower,BoundedContinuousFunction.neg_apply,integral_neg,neg_neg] using (pos (-f)).neg

end DRSelection.OuterWeak
