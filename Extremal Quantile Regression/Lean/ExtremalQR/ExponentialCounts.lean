import ExtremalQR.PoissonWindow
import ExtremalQR.Tightness
import ExtremalQR.OrderLimits

/-! The Poisson count appearing in a finite window must agree with the
arrival representation (4.6). For exponential spacings the density cancels
after tilting by the exponential of the arrival time. Each convolution then
amounts to integrating a polynomial over the remaining time interval. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess
noncomputable section

def arrivalTime {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i w

private def tilt (t : ℝ) := (Iic t).indicator Real.exp

private theorem tilt_meas (t : ℝ) : Measurable (tilt t) :=
  Real.continuous_exp.measurable.indicator measurableSet_Iic

private theorem tilt_bound (t s : ℝ) : ‖tilt t s‖ ≤ Real.exp t := by
  by_cases h : s ≤ t
  · simp [tilt,h,(Real.exp_pos _).le]
  · simp [tilt,h,(Real.exp_pos _).le]

private theorem tilt_add (t s x : ℝ) : tilt t (s+x) = Real.exp x * tilt (t-x) s := by
  by_cases h : s+x ≤ t
  · simp [tilt,h,(le_sub_iff_add_le).mpr h,Real.exp_add,mul_comm]
  · simp [tilt,h,mt (le_sub_iff_add_le.mp) h]

theorem unit_exponential_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure 1) = ∫ x, (Ici (0:ℝ)).indicator (fun x => Real.exp (-x)*f x) x := by
  change (∫ x, f x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal)
    (ae_of_all _ fun x => by rw [exponentialPDF_eq]; exact ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : 0 ≤ x <;> simp [exponentialPDF_eq,hx,ENNReal.toReal_ofReal,(Real.exp_pos _).le]

private theorem integrate_next {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S X : Ω → ℝ) (ms : Measurable S) (mx : Measurable X)
    (hi : IndepFun S X P) (law : P.map X = expMeasure 1)
    (F : ℝ × ℝ → ℝ) (mF : Measurable F) (M : ℝ) (bound : ∀ z, ‖F z‖ ≤ M) :
    (∫ w, F (S w,X w) ∂P) = ∫ x, ∫ w, F (S w,x) ∂P ∂expMeasure 1 := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  have law' := (indepFun_iff_map_prod_eq_prod_map_map ms.aemeasurable mx.aemeasurable).mp hi
  rw [law] at law'
  have hiF : Integrable F ((P.map S).prod (expMeasure 1)) :=
    (integrable_const M).mono' mF.aestronglyMeasurable (.of_forall bound)
  rw [← integral_map (ms.prodMk mx).aemeasurable mF.aestronglyMeasurable,law',
    integral_prod_symm F hiF]
  apply integral_congr_ae
  exact .of_forall fun x => integral_map ms.aemeasurable
    (mF.comp (measurable_id.prodMk (measurable_const (a := x)))).aestronglyMeasurable

private theorem exp_poly_step (t : ℝ) (n : ℕ) :
    (∫ x, Real.exp x*(if 0 ≤ t-x then (t-x)^n/n.factorial else 0) ∂expMeasure 1) =
      if 0 ≤ t then t^(n+1)/(n+1).factorial else 0 := by
  rw [unit_exponential_integral]
  have eq (x : ℝ) :
      (Ici (0:ℝ)).indicator (fun x => Real.exp (-x) *
        (Real.exp x * (if 0 ≤ t-x then (t-x)^n/n.factorial else 0))) x =
        (Icc 0 t).indicator (fun x => (t-x)^n/(n.factorial:ℝ)) x := by
    by_cases h : 0 ≤ x <;> by_cases u : x ≤ t <;>
      simp [h,u,sub_nonneg.mpr,sub_nonneg,← mul_assoc,← Real.exp_add]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc]
  split_ifs with ht
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n),
      sub_self,sub_zero,integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,div_div]
  · simp [Icc_eq_empty ht]

/-- The exponentially tilted law of the (n)-th arrival on a finite time
interval. This includes the convention that the zeroth arrival is at zero. -/
theorem tilted_arrival_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (mx : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (law : ∀ i, P.map (X i) = expMeasure 1) (n : ℕ) (t : ℝ) :
    (∫ w, (Iic t).indicator Real.exp (arrivalTime X n w) ∂P) =
      if 0 ≤ t then t^n/n.factorial else 0 := by
  change (∫ w, tilt t (arrivalTime X n w) ∂P) = _
  induction n generalizing t with
  | zero =>
    by_cases h : 0 ≤ t <;> simp [tilt,arrivalTime,h]
  | succ n ih =>
    have ms : Measurable (arrivalTime X n) := Finset.measurable_sum _ fun i _ => mx i
    have indep : IndepFun (arrivalTime X n) (X n) P := by
      have eq : arrivalTime X n = ∑ j ∈ Finset.range n, X j := by
        funext w
        simp only [arrivalTime,Finset.sum_apply]
      rw [eq]
      exact hi.indepFun_sum_range_succ mx n
    let F := fun z : ℝ × ℝ => tilt t (z.1+z.2)
    have mf : Measurable F := (tilt_meas _).comp (measurable_fst.add measurable_snd)
    have ex := integrate_next P (arrivalTime X n) (X n) ms (mx n) indep (law n) F mf
      (Real.exp t) (fun z => tilt_bound _ _)
    have eq (w : Ω) : tilt t (arrivalTime X (n+1) w) = F (arrivalTime X n w,X n w) := by
      simp [arrivalTime,F,Finset.sum_range_succ]
    simp_rw [eq]
    rw [ex]
    change (∫ x, ∫ w, tilt t (arrivalTime X n w+x) ∂P ∂expMeasure 1) = _
    simp_rw [tilt_add,integral_const_mul,ih]
    exact exp_poly_step t n

theorem exponential_survival {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one, ← cdf_eq_real]
  have hc := exponentialCDFReal_eq (r := 1) (by norm_num) t
  simp only [exponentialCDFReal, if_pos ht, one_mul] at hc
  rw [hc]
  ring

/-- The probability that exactly n arrivals have occurred by t and the next
waiting time from t exceeds u. In particular u=0 gives the Poisson mass at n. -/
theorem arrival_count_and_residual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (mx : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (law : ∀ i, P.map (X i) = expMeasure 1)
    (n : ℕ) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    P.real {w | arrivalTime X n w ≤ t ∧ t+u < arrivalTime X (n+1) w} =
      Real.exp (-u) * poissonPMFReal ⟨t,ht⟩ n := by
  classical
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  let S := arrivalTime X n
  have ms : Measurable S := Finset.measurable_sum _ fun i _ => mx i
  have eq : S = ∑ j ∈ Finset.range n, X j := by funext w; simp [S,arrivalTime,Finset.sum_apply]
  have ind : IndepFun S (X n) P := eq ▸ hi.indepFun_sum_range_succ mx n
  let A := {z : ℝ × ℝ | z.1 ≤ t ∧ t+u < z.1+z.2}
  have ma : MeasurableSet A := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
  let F := A.indicator (fun _ => (1:ℝ))
  have mf : Measurable F := measurable_const.indicator ma
  have eqset : {w | arrivalTime X n w ≤ t ∧ t+u < arrivalTime X (n+1) w} =
      (fun w => (S w,X n w)) ⁻¹' A := by ext w; simp [A,S,arrivalTime,Finset.sum_range_succ]
  have joint := (indepFun_iff_map_prod_eq_prod_map_map ms.aemeasurable (mx n).aemeasurable).mp ind
  rw [law n] at joint
  have evaluate (s : ℝ) : (∫ x, F (s,x) ∂expMeasure 1) = Real.exp (-(t+u)) * tilt t s := by
    by_cases hs : s ≤ t
    · have eqF (x : ℝ) : F (s,x) = (Ioi (t+u-s)).indicator (fun _ => (1:ℝ)) x := by
        by_cases hx : t+u-s < x
        · simp [F,A,hs,hx,show t+u < s+x by linarith]
        · simp [F,A,hs,hx,show ¬ t+u < s+x by linarith]
      simp_rw [eqF]
      rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_one,exponential_survival (by linarith)]
      rw [tilt,indicator_of_mem (show s ∈ Iic t from hs), ← Real.exp_add]
      congr 1
      ring
    · have eqF (x : ℝ) : F (s,x) = 0 := by simp [F,A,hs]
      simp [eqF,tilt,hs]
  rw [eqset,measureReal_def,← Measure.map_apply (ms.prodMk (mx n)) ma,joint]
  change ((P.map S).prod (expMeasure 1)).real A = _
  rw [← integral_indicator_one ma]
  change (∫ z, F z ∂(P.map S).prod (expMeasure 1)) = _
  have iF : Integrable F ((P.map S).prod (expMeasure 1)) := (integrable_const _).indicator ma
  rw [integral_prod F iF]
  simp_rw [evaluate]
  rw [integral_const_mul, integral_map ms.aemeasurable (tilt_meas t).aestronglyMeasurable]
  change Real.exp (-(t+u))*(∫ w, (Iic t).indicator Real.exp (arrivalTime X n w) ∂P) = _
  rw [tilted_arrival_integral P X mx hi law,if_pos ht]
  simp only [poissonPMFReal,NNReal.coe_mk,neg_add_rev,Real.exp_add]
  ring

/-- The finite sum in the intercept-only limit is the CDF of the actual
exponential arrival in (4.6) for every positive integer arrival index. -/
theorem arrival_cdf_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (mx : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (law : ∀ i, P.map (X i) = expMeasure 1) (j : ℕ)
    (t : ℝ) (ht : 0 ≤ t) :
    P.real {w | arrivalTime X (j+1) w ≤ t} = OrderLimits.arrivalCDF j t := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  let A : ℕ → Set Ω := fun n => {w | arrivalTime X n w ≤ t}
  have mA n : MeasurableSet (A n) :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => mx i) measurable_const
  have nonneg (i) : ∀ᵐ w ∂P, 0 ≤ X i w := by
    have zero : P (X i ⁻¹' Iic 0) = 0 := by
      rw [← Measure.map_apply (mx i) measurableSet_Iic, law i, ← measureReal_eq_zero_iff, ← cdf_eq_real]
      simpa [exponentialCDFReal] using exponentialCDFReal_eq (r := 1) (by norm_num) 0
    exact ae_iff.mpr (measure_mono_null (fun w h => le_of_lt (lt_of_not_ge h)) zero)
  have step (n) : P.real (A (n+1)) = P.real (A n) - t^n/n.factorial * Real.exp (-t) := by
    have subset : A (n+1) ≤ᵐ[P] A n := by
      filter_upwards [nonneg n] with w hn
      intro hw
      change arrivalTime X n w ≤ t
      change arrivalTime X (n+1) w ≤ t at hw
      simpa [arrivalTime,Finset.sum_range_succ] using
        (show (∑ i ∈ Finset.range n, X i w) ≤ t by
          simp only [arrivalTime, Finset.sum_range_succ] at hw; linarith)
    have same : (A n ∩ A (n+1) : Set Ω) =ᵐ[P] A (n+1) := by
      filter_upwards [subset] with w h
      apply propext
      exact ⟨And.right, fun h' => ⟨h h',h'⟩⟩
    have hmeq : P.real (A n ∩ A (n+1)) = P.real (A (n+1)) :=
      congrArg ENNReal.toReal (measure_congr same)
    have hmass := arrival_count_and_residual P X mx hi law n t 0 ht le_rfl
    have hset : A n \ (A n ∩ A (n+1)) = {w | arrivalTime X n w ≤ t ∧ t < arrivalTime X (n+1) w} := by
      ext w
      simp only [A,mem_diff,mem_inter_iff,mem_setOf_eq,not_and,not_le]
      tauto
    simp only [add_zero,neg_zero,Real.exp_zero,one_mul,poissonPMFReal,NNReal.coe_mk] at hmass
    rw [← hset,measureReal_diff inter_subset_left ((mA n).inter (mA _)),hmeq] at hmass
    rw [show Real.exp (-t)*t^n/(n.factorial:ℝ) = t^n/n.factorial*Real.exp (-t) by ring] at hmass
    linarith
  have all (n : ℕ) : P.real (A n) = 1 - ∑ i ∈ Finset.range n, t^i/i.factorial * Real.exp (-t) := by
    induction n with
    | zero => simp [A,arrivalTime,ht]
    | succ n ih => rw [step,ih,Finset.sum_range_succ]; ring
  exact all (j+1)

end
end ExtremalQR.PointProcess
