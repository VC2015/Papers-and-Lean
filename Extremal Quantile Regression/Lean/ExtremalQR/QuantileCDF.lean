import ExtremalQR.Centering
import ExtremalQR.Extreme
import ExtremalQR.ScoreWeak
import Mathlib.Probability.Distributions.Gaussian

/-! For an intercept-only quantile, the count of responses below a
proposed cutoff determines which side of the cutoff an optimizer lies on.
The two count bounds can differ at an integer rank. After normalization,
their probabilities coincide in the limit if the limiting score has no
atom at the limiting cutoff. -/

namespace ExtremalQR.QuantileCDF

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

/-- The right tail of a weakly converging score law at a moving cutoff
converges whenever the limit law has no mass at that cutoff. Both the
strict and the weak inequalities give the same limit. -/
theorem moving_cutoff {I : Type*} {l : Filter I}
    (ν : I → ProbabilityMeasure ℝ) (P : ProbabilityMeasure ℝ)
    (a : I → ℝ) (b : ℝ) (hν : Tendsto ν l (𝓝 P)) (ha : Tendsto a l (𝓝 b))
    (hb : P.toMeasure {b} = 0) :
    Tendsto (fun i => (ν i).toMeasure (Ioi (a i))) l (𝓝 (P.toMeasure (Ici b))) ∧
    Tendsto (fun i => (ν i).toMeasure (Ici (a i))) l (𝓝 (P.toMeasure (Ici b))) := by
  have hc := Centering.tendsto_center hν ha
  have map0 (Q : ProbabilityMeasure ℝ) (x : ℝ) :
      (Centering.center Q x).toMeasure {0} = Q.toMeasure {x} := by
    unfold Centering.center
    rw [ProbabilityMeasure.map_apply' _ _ (measurableSet_singleton _)]
    congr 1
    ext
    simp [sub_eq_zero]
  have mapIoi (Q : ProbabilityMeasure ℝ) (x : ℝ) :
      (Centering.center Q x).toMeasure (Ioi 0) = Q.toMeasure (Ioi x) := by
    unfold Centering.center
    rw [ProbabilityMeasure.map_apply' _ _ measurableSet_Ioi]
    congr 1
    ext
    simp [sub_pos]
  have mapIci (Q : ProbabilityMeasure ℝ) (x : ℝ) :
      (Centering.center Q x).toMeasure (Ici 0) = Q.toMeasure (Ici x) := by
    unfold Centering.center
    rw [ProbabilityMeasure.map_apply' _ _ measurableSet_Ici]
    congr 1
    ext
    simp [sub_nonneg]
  have heq : P.toMeasure (Ioi b) = P.toMeasure (Ici b) := by
    have hu : Ici b = Ioi b ∪ {b} := by ext; simp [le_iff_lt_or_eq, eq_comm]
    rw [hu, measure_union _ (measurableSet_singleton _), hb, add_zero]
    exact disjoint_singleton_right.mpr (by simp)
  constructor
  · have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hc
      (E := Ioi 0) (by simpa [frontier_Ioi, map0] using hb)
    simpa only [mapIoi, heq] using h
  · have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hc
      (E := Ici 0) (by simpa [frontier_Ici, map0] using hb)
    simpa only [mapIci] using h

/-- A weak limit for the standardized count gives the CDF limit of
every selected regression-quantile minimizer at the original cutoff.
The rank sequence `τ n * (s n).card` may take integer values. The
samples and their index sets may depend on `n`. -/
theorem optimizer_cdf_of_score {Ω : Type*} {ι : ℕ → Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (s : (n : ℕ) → Finset (ι n)) (u : (n : ℕ) → ι n → Ω → ℝ)
    (τ cutoff center scale : ℕ → ℝ) (z w : ℕ → Ω → ℝ)
    (hscale : ∀ n, 0 < scale n) (hw : ∀ n, Measurable (w n))
    (hscore : ∀ n ω, w n ω =
      (((s n).filter (fun i => u n i ω ≤ cutoff n)).card - center n) / scale n)
    (hmin : ∀ n ω y, (∑ i ∈ s n, Extreme.checkLoss (τ n) (u n i ω - z n ω)) ≤
      ∑ i ∈ s n, Extreme.checkLoss (τ n) (u n i ω - y))
    (ν : ProbabilityMeasure ℝ) (b : ℝ)
    (hwlim : Tendsto (fun n => P.map (hw n).aemeasurable) atTop (𝓝 ν))
    (hcut : Tendsto (fun n => (τ n * (s n).card - center n) / scale n) atTop (𝓝 b))
    (hb : ν.toMeasure {b} = 0) :
    Tendsto (fun n => P.toMeasure.real {ω | z n ω ≤ cutoff n}) atTop (𝓝 (ν.toMeasure.real (Ici b))) := by
  let a := fun n => (τ n * (s n).card - center n) / scale n
  have hmov := moving_cutoff (fun n => P.map (hw n).aemeasurable) ν a b hwlim hcut hb
  have hcmp (n : ℕ) :
      ((P.map (hw n).aemeasurable).toMeasure (Ioi (a n)) ≤ P.toMeasure {ω | z n ω ≤ cutoff n}) ∧
      (P.toMeasure {ω | z n ω ≤ cutoff n} ≤ (P.map (hw n).aemeasurable).toMeasure (Ici (a n))) := by
    rw [ProbabilityMeasure.map_apply' _ _ measurableSet_Ioi, ProbabilityMeasure.map_apply' _ _ measurableSet_Ici]
    constructor
    · apply measure_mono
      intro ω hω
      change a n < w n ω at hω
      rw [hscore] at hω
      have h := (div_lt_div_iff_of_pos_right (hscale n)).mp hω
      exact (Extreme.optimizer_count_bounds (s n) (fun i => u n i ω) (τ n) _ _ (hmin n ω)).2
        ((sub_lt_sub_iff_right _).mp h)
    · apply measure_mono
      intro ω hω
      change a n ≤ w n ω
      rw [hscore]
      apply div_le_div_of_nonneg_right _ (hscale n).le
      exact sub_le_sub_right ((Extreme.optimizer_count_bounds (s n) (fun i => u n i ω)
        (τ n) _ _ (hmin n ω)).1 hω) _
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le hmov.1 hmov.2 (fun n => (hcmp n).1)
    (fun n => (hcmp n).2)
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- Every cutoff is a continuity point for the standard Gaussian law. -/
theorem gaussian_has_no_cutoff_atom (b : ℝ) : gaussianReal 0 1 {b} = 0 :=
  gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton b)

/-- In the iid intercept model, the only population limit required
beyond the intermediate rank conditions is the limit of the standardized
rank at the proposed cutoff. The score CLT follows here from the
independent observations. This version includes integer ranks. -/
theorem iid_intermediate_optimizer_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (ν : ProbabilityMeasure ℝ)
    (T : ℕ → ℕ) (p τ cut : ℕ → ℝ) (X : ∀ n, Fin (T n) → Ω → ℝ)
    (hm : ∀ n i, Measurable (X n i)) (hi : ∀ n, iIndepFun (X n) P.toMeasure)
    (hlaw : ∀ n i, P.toMeasure.map (X n i) = ν.toMeasure)
    (hprob : ∀ n, ν.toMeasure.real (Iic (cut n)) = p n)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hp' : ∀ n, p n ≤ 1)
    (hsmall : Tendsto p atTop (𝓝 0)) (hcount : Tendsto (fun n => p n * (T n : ℝ)) atTop atTop)
    (z : ℕ → Ω → ℝ) (hmin : ∀ n ω y,
      (∑ i, Extreme.checkLoss (τ n) (X n i ω - z n ω)) ≤
        ∑ i, Extreme.checkLoss (τ n) (X n i ω - y))
    (b : ℝ) (hcut : Tendsto (fun n => (τ n * (T n : ℝ) - p n * T n) /
      Real.sqrt (p n * T n)) atTop (𝓝 b)) :
    Tendsto (fun n => P.toMeasure.real {ω | z n ω ≤ cut n}) atTop
      (𝓝 ((gaussianReal 0 1).real (Ici b))) := by
  let A (n : ℕ) := Iic (cut n)
  let w (n : ℕ) := ScoreWeak.score (X n) (A n) (p n)
  have hw (n : ℕ) : Measurable (w n) :=
    ScoreWeak.measurable_score _ (hm n) _ measurableSet_Iic _
  apply optimizer_cdf_of_score (ι := fun n => Fin (T n)) P (fun _ => Finset.univ) X
    τ cut (fun n => p n * T n) (fun n => Real.sqrt (p n * T n)) z w _ hw _ hmin
    ⟨gaussianReal 0 1, inferInstance⟩ b _ _ (gaussian_has_no_cutoff_atom b)
  · intro n
    exact Real.sqrt_pos_of_pos (mul_pos (hp n) (by exact_mod_cast hT n))
  · intro n ω
    dsimp [w, A, ScoreWeak.score, Intermediate.eventHit]
    congr 1
    rw [Finset.sum_sub_distrib]
    simp [Set.indicator, Finset.sum_boole, mul_comm]
  · exact ScoreWeak.iid_score_weak P.toMeasure ν.toMeasure T p X hm hi hlaw A
      (fun _ => measurableSet_Iic) hprob hT hp hp' hsmall hcount
  · simpa using hcut


/-- Equation (5.4) in the iid uniform intercept model. Here `β(τ)=τ`
and the spacing in (5.2) is `(m-1)τ`. This yields the Gaussian variance
`(m-1)⁻²` predicted by the tail index `ξ=-1`. The convergence holds at
every real CDF threshold for every sequence of minimizing intercepts. -/
theorem uniform_intermediate_quantile_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (T : ℕ → ℕ) (τ : ℕ → ℝ)
    (X : ∀ n, Fin (T n) → Ω → ℝ) (hX : ∀ n i, Measurable (X n i))
    (hi : ∀ n, iIndepFun (X n) P.toMeasure)
    (hlaw : ∀ n i, P.toMeasure.map (X n i) = volume.restrict (Ioc (0:ℝ) 1))
    (hT : ∀ n, 0 < T n) (hτ : ∀ n, 0 < τ n) (hτ' : ∀ n, τ n ≤ 1)
    (hsmall : Tendsto τ atTop (𝓝 0)) (hcount : Tendsto (fun n => τ n * T n) atTop atTop)
    (z : ℕ → Ω → ℝ) (hmin : ∀ n ω y,
      (∑ i, Extreme.checkLoss (τ n) (X n i ω - z n ω)) ≤
        ∑ i, Extreme.checkLoss (τ n) (X n i ω - y))
    (m : ℝ) (hm : 1 < m) (v : ℝ) :
    Tendsto (fun n => P.toMeasure.real
      {ω | Real.sqrt (τ n * T n) / ((m-1)*τ n) * (z n ω - τ n) ≤ v})
      atTop (𝓝 (cdf (gaussianReal 0 ⟨((m-1)⁻¹)^2, sq_nonneg _⟩) v)) := by
  let ν : ProbabilityMeasure ℝ := ⟨volume.restrict (Ioc 0 1), ⟨by simp [Real.volume_Ioc]⟩⟩
  let N (n : ℕ) := τ n * (T n : ℝ)
  let y := (m-1)*v
  let f (n : ℕ) := 1 + y / Real.sqrt (N n)
  let p (n : ℕ) := if 0 < τ n * f n ∧ τ n * f n ≤ 1 then τ n * f n else τ n
  have hN (n : ℕ) : 0 < N n := mul_pos (hτ n) (by exact_mod_cast hT n)
  have hroot : Tendsto (fun n => Real.sqrt (N n)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).comp hcount
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa [f] using (tendsto_const_nhds (x := y)).div_atTop hroot |>.const_add 1
  have hsmall' : Tendsto (fun n => τ n * f n) atTop (𝓝 0) := by simpa using hsmall.mul hf
  have heq : ∀ᶠ n in atTop, p n = τ n * f n := by
    filter_upwards [hf.eventually_const_lt (by norm_num : (0:ℝ) < 1),
      hsmall'.eventually_le_const (by norm_num : (0:ℝ) < 1)] with n hn hn'
    exact if_pos ⟨mul_pos (hτ n) hn, hn'⟩
  have hp (n : ℕ) : 0 < p n ∧ p n ≤ 1 := by
    by_cases h : 0 < τ n * f n ∧ τ n * f n ≤ 1
    · simp [p, h, h.1, h.2]
    · simpa [p, h] using And.intro (hτ n) (hτ' n)
  have hprob (n : ℕ) : ν.toMeasure.real (Iic (p n)) = p n := by
    have hI : Iic (p n) ∩ Ioc (0:ℝ) 1 = Ioc (0:ℝ) (p n) := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1,h.1⟩
      · exact fun h => ⟨h.2,h.1,h.2.trans (hp n).2⟩
    change (volume.restrict (Ioc (0:ℝ) 1)).real _ = _
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal (hp n).1.le]
  have hpN : Tendsto (fun n => p n * (T n : ℝ)) atTop atTop := by
    apply (hcount.atTop_mul_pos (by norm_num : (0:ℝ) < 1) hf).congr'
    filter_upwards [heq] with n hn
    rw [hn]
    ring
  have hthreshold : Tendsto
      (fun n => (τ n * (T n : ℝ) - p n * T n) / Real.sqrt (p n * T n)) atTop (𝓝 (-y)) := by
    have hden : Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 1) := by
      simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hf
    have hr : Tendsto (fun n => -y / Real.sqrt (f n)) atTop (𝓝 (-y)) := by
      simpa using (tendsto_const_nhds (x := -y)).div hden (by norm_num)
    apply hr.congr'
    · filter_upwards [heq, hf.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with n hn hfn
      rw [hn, show τ n * f n * (T n : ℝ) = N n * f n by dsimp [N]; ring,
        Real.sqrt_mul (hN n).le]
      have hp₁ := (Real.sqrt_pos.mpr (hN n)).ne'
      have hp₂ := (Real.sqrt_pos.mpr hfn).ne'
      have hsq := Real.sq_sqrt (hN n).le
      change -y / Real.sqrt (f n) =
        (N n - N n * (1 + y / Real.sqrt (N n))) / (Real.sqrt (N n) * Real.sqrt (f n))
      field_simp [hp₁, hp₂]
      linear_combination -(y * Real.sqrt (f n)) * hsq
  have hc := iid_intermediate_optimizer_cdf P ν T p τ p X hX hi hlaw hprob hT
    (fun n => (hp n).1) (fun n => (hp n).2) (hsmall'.congr' (heq.mono fun _ h => h.symm)) hpN z hmin (-y) hthreshold
  have hm' := sub_pos.mpr hm
  have hGauss : (gaussianReal 0 1).real (Ici (-y)) =
      cdf (gaussianReal 0 ⟨((m-1)⁻¹)^2, sq_nonneg _⟩) v := by
    let c := -(m-1)⁻¹
    have hmap : (gaussianReal 0 1).map (c * ·) = gaussianReal 0 ⟨((m-1)⁻¹)^2, sq_nonneg _⟩ := by
      simpa [c] using (gaussianReal_map_const_mul (μ := 0) (v := 1) c)
    rw [cdf_eq_real, ← hmap]
    simp only [measureReal_def]
    rw [Measure.map_apply (show Measurable (fun x : ℝ => c*x) from measurable_id.const_mul c) measurableSet_Iic]
    congr 2
    ext a
    change -y ≤ a ↔ c*a ≤ v
    rw [show c*a = (-a)/(m-1) by dsimp [c]; ring, div_le_iff₀ hm']
    dsimp [y]
    constructor <;> intro h <;> linarith
  rw [← hGauss]
  apply hc.congr'
  filter_upwards [heq] with n hn
  congr 2
  ext ω
  rw [hn]
  change z n ω ≤ τ n * (1 + y / Real.sqrt (N n)) ↔
    Real.sqrt (N n) / ((m-1)*τ n) * (z n ω - τ n) ≤ v
  have hr := Real.sqrt_pos.mpr (hN n)
  have hd := mul_pos hm' (hτ n)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd,
    show τ n * (1 + y/Real.sqrt (N n)) = τ n + (τ n*y)/Real.sqrt (N n) by ring,
    ← sub_le_iff_le_add', le_div_iff₀ hr]
  dsimp [y]
  constructor <;> intro h <;> linarith


end

end ExtremalQR.QuantileCDF
