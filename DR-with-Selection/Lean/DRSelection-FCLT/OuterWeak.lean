import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Outer expectations of bounded, possibly nonmeasurable random elements. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section
namespace DRSelection.OuterWeak

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Hoffmann–Jørgensen upper expectation of a bounded real function:
the infimum of expectations of integrable measurable pointwise majorants. -/
noncomputable def upper (P : Measure Ω) (f : Ω → ℝ) : ℝ :=
  sInf {a | ∃ g : Ω → ℝ, Measurable g ∧ Integrable g P ∧ (∀ w, f w ≤ g w) ∧
    (∫ w, g w ∂P) = a}

/-- The corresponding lower expectation. -/
noncomputable def lower (P : Measure Ω) (f : Ω → ℝ) : ℝ := -upper P (fun w => -f w)

private theorem upper_between (P : Measure Ω) (f g h : Ω → ℝ)
    (hh : Measurable h) (ig : Integrable g P) (ih : Integrable h P)
    (lo : ∀ w, g w ≤ f w) (hi : ∀ w, f w ≤ h w) :
    (∫ w, g w ∂P) ≤ upper P f ∧ upper P f ≤ (∫ w, h w ∂P) := by
  let A : Set ℝ := {a | ∃ q : Ω → ℝ, Measurable q ∧ Integrable q P ∧
    (∀ w, f w ≤ q w) ∧ (∫ w, q w ∂P) = a}
  have hm : ∫ w, h w ∂P ∈ A := ⟨h, hh, ih, hi, rfl⟩
  have hb : ∀ a ∈ A, (∫ w, g w ∂P) ≤ a := by
    rintro _ ⟨q, _, iq, hq, rfl⟩
    exact integral_mono ig iq (fun w => (lo w).trans (hq w))
  exact ⟨le_csInf ⟨_, hm⟩ hb, csInf_le ⟨_, hb⟩ hm⟩

private theorem lower_between (P : Measure Ω) (f g h : Ω → ℝ)
    (hg : Measurable g) (ig : Integrable g P) (ih : Integrable h P)
    (lo : ∀ w, g w ≤ f w) (hi : ∀ w, f w ≤ h w) :
    (∫ w, g w ∂P) ≤ lower P f ∧ lower P f ≤ (∫ w, h w ∂P) := by
  have hp := upper_between P (fun w => -f w) (fun w => -h w) (fun w => -g w)
    hg.neg ih.neg ig.neg (fun w => neg_le_neg (hi w)) (fun w => neg_le_neg (lo w))
  simp only [integral_neg] at hp
  exact ⟨le_neg_of_le_neg hp.2, neg_le_of_neg_le hp.1⟩

/-- For a measurable, integrable variable both envelopes give its usual expectation. -/
theorem expectations_of_measurable (P : Measure Ω) (g : Ω → ℝ) (hg : Measurable g)
    (ig : Integrable g P) :
    upper P g = ∫ w, g w ∂P ∧ lower P g = ∫ w, g w ∂P := by
  have hu := upper_between P g g g hg ig ig (fun _ => le_rfl) (fun _ => le_rfl)
  have hl := lower_between P g g g hg ig ig (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨le_antisymm hu.2 hu.1, le_antisymm hl.2 hl.1⟩

/-- Upper and lower expectations differ from a measurable proxy expectation by at most
the tolerance plus the discrepancy bound times the outer probability of a bad observation. -/
theorem discrepancy_bounds (P : ProbabilityMeasure Ω) (f g : Ω → ℝ)
    (hg : Measurable g) (ig : Integrable g (P : Measure Ω)) (M : ℝ)
    (hM : ∀ w, |f w - g w| ≤ M) (ε : ℝ) (hε : 0 ≤ ε) :
    let c := ε + (P : Measure Ω).real {w | ε ≤ |f w - g w|} * M
    |upper P f - ∫ w, g w ∂(P : Measure Ω)| ≤ c ∧
    |lower P f - ∫ w, g w ∂(P : Measure Ω)| ≤ c := by
  let A := {w | ε ≤ |f w - g w|}
  let T := toMeasurable (P : Measure Ω) A
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  let d := fun w => ε + T.indicator (fun _ => M) w
  have hd : Measurable d := measurable_const.add (measurable_const.indicator hT)
  have id' : Integrable d (P : Measure Ω) :=
    (integrable_const _).add ((integrable_const _).indicator hT)
  have hpoint w : |f w - g w| ≤ d w := by
    by_cases hw : w ∈ T
    · simp only [d, indicator_of_mem hw] 
      linarith [hM w]
    · have hout : w ∉ A := fun ha => hw (subset_toMeasurable _ _ ha)
      simpa only [d, indicator_of_not_mem hw, add_zero] using (lt_of_not_ge hout).le
  have ulo w : g w - d w ≤ f w := by linarith [(abs_le.mp (hpoint w)).1]
  have uhi w : f w ≤ g w + d w := by linarith [(abs_le.mp (hpoint w)).2]
  have hu := upper_between (P : Measure Ω) f (fun w => g w - d w) (fun w => g w + d w)
    (hg.add hd) (ig.sub id') (ig.add id') ulo uhi
  have hl := lower_between (P : Measure Ω) f (fun w => g w - d w) (fun w => g w + d w)
    (hg.sub hd) (ig.sub id') (ig.add id') ulo uhi
  rw [integral_sub ig id', integral_add ig id'] at hu hl
  have formula : (∫ w, d w ∂(P : Measure Ω)) = ε + (P : Measure Ω).real A * M := by
    simp only [d, integral_add (integrable_const ε) ((integrable_const M).indicator hT),
      integral_const, measureReal_univ_eq_one, one_smul, integral_indicator_const M hT,
      smul_eq_mul, T, measureReal_def, measure_toMeasurable, measure_univ, ENNReal.toReal_one, one_mul]
  rw [formula] at hu hl
  constructor <;> apply abs_le.mpr <;> constructor <;> dsimp [A] at * <;> linarith

/-- Large local oscillations of a continuous test over shrinking balls can only occur
inside closed sets whose probabilities tend to zero along a subsequence. -/
theorem closed_oscillation_sets {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : ProbabilityMeasure E) {f : E → ℝ} (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ → ℝ) (F : ℕ → Set E), (∀ k, 0 < r k) ∧ (∀ k, IsClosed (F k)) ∧
      (⨅ k, (μ : Measure E) (F k)) = 0 ∧
      ∀ k x y, dist x y ≤ r k → ε ≤ dist (f y) (f x) → x ∈ F k := by
  obtain ⟨r, hr, hrpos, hrzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let B (k : ℕ) := {x : E | ∃ y, dist x y ≤ r k ∧ ε ≤ dist (f y) (f x)}
  let F (k : ℕ) := closure (B k)
  have hanti : Antitone F := by
    intro i j hij
    apply closure_mono
    rintro x ⟨y, hy, hxy⟩
    exact ⟨y, hy.trans (hr.antitone hij), hxy⟩
  have hempty : (⋂ k, F k) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨d, hd, hfx⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (by linarith)
    obtain ⟨k, hk⟩ := (hrzero.eventually_lt_const (show 0 < d / 2 by linarith)).exists
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hx k) (d/2) (by linarith)
    obtain ⟨y, hzy, hosc⟩ := hz
    have hzx : dist z x < d := by rw [dist_comm]; linarith
    have hyx : dist y x < d := by
      have := dist_triangle x z y
      rw [dist_comm y x]
      linarith
    have htri := dist_triangle (f y) (f x) (f z)
    rw [dist_comm (f x) (f z)] at htri
    linarith [hfx hzx,hfx hyx]
  have hzero : (⨅ k, (μ : Measure E) (F k)) = 0 := by
    rw [← hanti.measure_iInter (fun _ => isClosed_closure.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, hempty, measure_empty]
  exact ⟨r, F, hrpos, fun _ => isClosed_closure, hzero, fun k x y hd ht =>
    subset_closure (show x ∈ B k from ⟨y, hd, ht⟩)⟩

/-- A continuous scalar test preserves approximation in outer probability whenever
the measurable oracle converges weakly. For fixed test tolerance, the closed sets
of points permitting a large oscillation over shrinking balls decrease to the empty set. -/
theorem continuous_test_close
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ωn n)) (X Y : ∀ n, Ωn n → E)
    (hX : ∀ n, Measurable (X n)) (μ : ProbabilityMeasure E)
    (hweak : Tendsto (fun n => (P n).map (hX n).aemeasurable) atTop (𝓝 μ))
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
        ((P n).map (hX n).aemeasurable : Measure E) (F k) + t := by
      filter_upwards [he] with n hn
      rw [ProbabilityMeasure.map_apply' _ _ (hF k).measurableSet]
      have hsub : {w | ε ≤ |f (Y n w) - f (X n w)|} ⊆
          (X n) ⁻¹' F k ∪ {w | r k ≤ dist (X n w) (Y n w)} := by
        intro w hw
        by_cases hd : r k ≤ dist (X n w) (Y n w)
        · exact Or.inr hd
        · exact Or.inl (hosc k (X n w) (Y n w) (le_of_not_ge hd) hw)
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left hn _))
    refine (limsup_le_limsup hnear).trans ?_
    rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)]
    exact add_le_add_right (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak
      (hF k)) _
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  exact (le_iInf step).trans hzero.le

/-- Unconditional Hoffmann–Jørgensen convergence, tested against every bounded
continuous real function on the Borel pseudometric state space. The approximating
process X is measurable; Y can be any function. The outer and inner expectations
converge to the same expectation under the oracle limit law. -/
theorem hj_of_measurable_approximation
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : ∀ n, ProbabilityMeasure (Ωn n)) (X Y : ∀ n, Ωn n → E)
    (hX : ∀ n, Measurable (X n)) (μ : ProbabilityMeasure E)
    (hweak : Tendsto (fun n => (P n).map (hX n).aemeasurable) atTop (𝓝 μ))
    (hclose : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => (P n : Measure (Ωn n)) {w | δ ≤ dist (X n w) (Y n w)}) atTop (𝓝 0))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => upper (P n) (fun w => f (Y n w))) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) ∧
    Tendsto (fun n => lower (P n) (fun w => f (Y n w))) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  let I := fun n => ∫ w, f (X n w) ∂(P n : Measure (Ωn n))
  have hI : Tendsto I atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak f
    refine h.congr' (Eventually.of_forall (fun n => ?_))
    exact integral_map (hX n).aemeasurable f.continuous.measurable.aestronglyMeasurable
  let bad := fun n ε => {w | ε ≤ |f (Y n w) - f (X n w)|}
  have bound n ε (hε : 0 ≤ ε) :=
    discrepancy_bounds (P n) (fun w => f (Y n w)) (fun w => f (X n w))
      (f.continuous.measurable.comp (hX n))
      ((f.integrable ((P n).map (hX n).aemeasurable : Measure E)).comp_aemeasurable
        (hX n).aemeasurable)
      (2 * ‖f‖) (fun w => f.dist_le_two_norm (Y n w) (X n w)) ε hε
  have transfer (u : ℕ → ℝ)
      (hb : ∀ n ε, 0 ≤ ε → |u n - I n| ≤ ε + (P n : Measure (Ωn n)).real (bad n ε) * (2 * ‖f‖)) :
      Tendsto u atTop (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    have hsmall : 0 < η / 4 := by linarith
    have he := continuous_test_close P X Y hX μ hweak hclose f f.continuous (η / 4) hsmall
    have hr : Tendsto (fun n => (P n : Measure (Ωn n)).real (bad n (η/4)) * (2 * ‖f‖))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, bad, measureReal_def] using
        ((ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞) ≠ ∞)).comp he).mul_const (2 * ‖f‖)
    filter_upwards [hr.eventually_lt_const hsmall,
      Metric.tendsto_nhds.mp hI (η/2) (by linarith)] with n hn hi
    have hdist := dist_triangle (u n) (I n) (∫ x, f x ∂(μ : Measure E))
    rw [Real.dist_eq (u n) (I n)] at hdist
    linarith [hb n (η/4) hsmall.le]
  exact ⟨transfer _ (fun n ε hε => (bound n ε hε).1),
    transfer _ (fun n ε hε => (bound n ε hε).2)⟩

end DRSelection.OuterWeak
