import ExtremalQR.CrossingLagRate
import Mathlib.Probability.Variance
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.PointProcess
noncomputable section

private theorem rare_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (ma : MeasurableSet A) (h : Ω → ℝ) (B : ℝ) (bound : ∀ w, |h w| ≤ B)
    (zero : ∀ w ∉ A, h w = 0) : |∫ w, h w ∂P| ≤ P.real A*B := by
  apply abs_integral_le_integral_abs.trans
  rw [← smul_eq_mul,← integral_indicator_const B ma]
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((integrable_const B).indicator ma)
  exact .of_forall fun w => by by_cases mem : w ∈ A <;> simp [mem,zero,bound]

private theorem variance_sum_covariances {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (f : ℕ → Ω → ℝ) (lp : ∀ i, MemLp (f i) 2 P) :
    variance (∑ i ∈ Finset.range n, f i) P = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ((∫ w, f i w*f j w ∂P)-(∫ w, f i w ∂P)*(∫ w, f j w ∂P)) := by
  rw [variance_def' (memLp_finset_sum' _ fun i _ => lp i)]
  simp only [Pi.pow_apply,Finset.sum_apply,pow_two,Finset.sum_mul_sum,Finset.sum_sub_distrib]
  have ip (i j) : Integrable (fun w => f i w*f j w) P := (lp i).integrable_mul (lp j)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => ip i j),
    integral_finset_sum _ (fun i _ => (lp i).integrable one_le_two),Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => ip i j

/-- Variance of a sum of bounded functions supported on crossing events.
The short-lag bound uses one marginal crossing probability. Polynomial
mixing controls the remaining lags. -/
theorem mixing_crossing_variance {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) (Z : ℕ → Ω → E)
    (marg : ∀ i, MeasurePreserving (Z i) P ν) (f : ℕ → E → ℝ) (mf : ∀ n, Measurable (f n))
    (B : ℝ) (bp : 0 < B) (bound : ∀ n x, |f n x| ≤ B)
    (p q : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < p n) (hq : ∀ᶠ n in atTop, 0 ≤ q n)
    (small : Tendsto (fun n => q n/p n) atTop (𝓝 0))
    (C M γ φ : ℝ) (hc : 0 ≤ C) (hm : 0 ≤ M) (hg : 0 < γ) (hg' : γ < 1)
    (decay : 1/(1-γ) < φ) (rate : Tendsto (fun n => q n^γ/p n) atTop (𝓝 0))
    (cross : ∀ᶠ n in atTop, ∃ A : Set E, MeasurableSet A ∧ ν.real A ≤ C*q n ∧ ∀ x ∉ A, f n x = 0)
    (mix : ∀ i s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic i)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (i+s))] V →
      |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ)) :
    Tendsto (fun n : ℕ => variance ((Real.sqrt (p n*n))⁻¹ • ∑ i ∈ Finset.range n, f n ∘ Z i) P)
      atTop (𝓝 0) := by
  let X := fun n i => f n ∘ Z i
  let a := fun n i j => (∫ w, X n i w*X n j w ∂P)-(∫ w, X n i w ∂P)*(∫ w, X n j w ∂P)
  let v := fun n => a n 0 0
  have sym n i j : a n i j = a n j i := by simp only [a,mul_comm]
  have mX n i : Measurable (X n i) := (mf n).comp (marg i).measurable
  have lp n i : MemLp (X n i) 2 P := MemLp.of_bound (mX n i).aestronglyMeasurable B
    (.of_forall fun w => bound n _)
  have push (i) (g : E → ℝ) (mg : Measurable g) : (∫ w, g (Z i w) ∂P) = ∫ x, g x ∂ν := by
    rw [← (marg i).map_eq,integral_map (marg i).measurable.aemeasurable mg.aestronglyMeasurable]
  have diag n i : a n i i = v n := by
    simp only [v,a,X,Function.comp_apply,push i (fun x => f n x*f n x) ((mf n).mul (mf n)),
      push 0 (fun x => f n x*f n x) ((mf n).mul (mf n)),push i _ (mf n),push 0 _ (mf n)]
  let D := 2*B^2*C
  have short : ∀ᶠ n in atTop, ∀ i j, |a n i j| ≤ D*q n := by
    filter_upwards [cross] with n ⟨A,ma,pr,zero⟩ i j
    let S := Z i ⁻¹' A
    have ms : MeasurableSet S := (marg i).measurable ma
    have mass : P.real S ≤ C*q n := (congrArg ENNReal.toReal ((marg i).measure_preimage ma.nullMeasurableSet)).le.trans pr
    have first := rare_integral P S ms (X n i) B (fun w => bound n _) (fun w hw => zero _ hw)
    have prod := rare_integral P S ms (fun w => X n i w*X n j w) (B*B)
      (fun w => by rw [abs_mul]; exact mul_le_mul (bound n _) (bound n _) (abs_nonneg _) bp.le)
      (fun w hw => by simp [X,zero (Z i w) hw])
    have other := rare_integral P univ MeasurableSet.univ (X n j) B (fun w => bound n _) (by simp)
    simp only [measureReal_univ_eq_one,one_mul] at other
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have pair := mul_le_mul first other (abs_nonneg _) (mul_nonneg measureReal_nonneg bp.le)
    dsimp only [D]
    nlinarith only [add_le_add prod pair, mul_le_mul_of_nonneg_right mass (sq_nonneg B)]
  have vd : Tendsto (fun n => v n/p n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => D*(q n/p n)) atTop (𝓝 0) by simpa using small.const_mul D)
    filter_upwards [short,hp] with n h pn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos pn,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h 0 0) pn.le
  have lag (i : ℕ → ℕ) : Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n (i n) (i n+s)|)/p n) atTop (𝓝 0) := by
    apply crossing_lag_sum hp hq _ D ((2*B)^2*M) γ φ (by dsimp [D]; positivity) (by positivity) hg hg' decay rate
      (short.mono fun n h s _ => h _ _)
    exact .of_forall fun n s hs => by
      rw [mul_assoc]
      exact bounded_score_covariance P _ _ (marg _).measurable (marg _).measurable _ _ (mf n) (mf n) B bp
        (bound n) (bound n) _ (fun U mU V mV => mix _ _ hs _
          (field_hit Z (I := Iic (i n)) (show i n ≤ i n from le_rfl) mU) _
          (field_hit Z (I := Ici (i n+s)) (show i n+s ≤ i n+s from le_rfl) mV))
  apply (score_covariance_sum p hp a v 0 diag vd lag (fun i => by
    simpa only [sym _ (i _+_) (i _)] using lag i)).congr'
  filter_upwards [hp] with n pn
  rw [variance_smul,variance_sum_covariances P n (X n) (lp n),inv_pow,Real.sq_sqrt (mul_nonneg pn.le (Nat.cast_nonneg n))]
  simp only [a,div_eq_inv_mul,mul_comm (p n)]
end
end ExtremalQR.PointProcess
