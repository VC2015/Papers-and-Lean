import ExtremalQR.RegressionMarkedWindow
import Mathlib.Probability.Moments.ComplexMGF

/-! A product-weight calculation identifies the whole law of a bounded
criterion sum on a finite window. We recover the distribution by testing
all real exponential tilts of the sum. Conditioning on the number of
arrivals keeps these tests bounded for each fixed tilt. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

private theorem bounded_mgf_identifies {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (mx : Measurable X) (my : Measurable Y)
    {H : ℝ} (bound : ∀ w, |X w| ≤ H) (eq : mgf X P = mgf Y Q) : P.map X = Q.map Y := by
  have zero : P = 0 ↔ Q = 0 := by
    have mass := congrFun eq 0
    rw [mgf_zero',mgf_zero'] at mass
    rw [← Measure.measure_univ_eq_zero,← Measure.measure_univ_eq_zero,← measureReal_eq_zero_iff,
      ← measureReal_eq_zero_iff,mass]
  have all : integrableExpSet X P = univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply (integrable_const (Real.exp (|t| * H))).mono' (Real.continuous_exp.measurable.comp
      (measurable_const.mul mx)).aestronglyMeasurable
    exact .of_forall fun w => by
      change ‖Real.exp (t*X w)‖ ≤ Real.exp (|t| * H)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans ((abs_mul t (X w)).le.trans
        (mul_le_mul_of_nonneg_left (bound w) (abs_nonneg t)))
  apply Measure.ext_of_complexMGF_eq mx.aemeasurable my.aemeasurable
  funext z
  exact eqOn_complexMGF_of_mgf' eq zero (show z.re ∈ interior (integrableExpSet X P) by simp [all])

/-- Sum the first n marked contributions along the successive exponential
arrivals; the ((n+1))-st spacing is used only to test the stopping event. -/
def firstArrivalSum {D V : Type*} [AddMonoid V] (g : ℝ → D → V) :
    (n : ℕ) → ℝ → (Fin (n+1) → ℝ × D) → V
  | 0, _, _ => 0
  | n+1, a, z => g (a+(z 0).1) (z 0).2 +
      firstArrivalSum g n (a+(z 0).1) (fun i => z i.succ)

theorem measurable_firstSum {D V : Type*} [MeasurableSpace D] [AddMonoid V]
    [MeasurableSpace V] [MeasurableAdd₂ V] (g : ℝ → D → V)
    (mg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin (n+1) → ℝ × D) => firstArrivalSum g n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have m0 : Measurable (fun z : ℝ × (Fin (n+2) → ℝ × D) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have mt := measurable_fst.add m0.fst
    have tail : Measurable (fun z : ℝ × (Fin (n+2) → ℝ × D) => fun i : Fin (n+1) => z.2 i.succ) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_snd
    exact (mg.comp (mt.prodMk m0.snd)).add (ih.comp (mt.prodMk tail))

private theorem firstSum_bound {D : Type*} (g : ℝ → D → ℝ) (H : ℝ)
    (hg : ∀ s x, |g s x| ≤ H) (n : ℕ) (a : ℝ) (z : Fin (n+1) → ℝ × D) :
    |firstArrivalSum g n a z| ≤ n*H := by
  induction n generalizing a with
  | zero => simp [firstArrivalSum]
  | succ n ih =>
    simp only [firstArrivalSum,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans ((add_le_add (hg _ _) (ih _ _)).trans_eq (add_comm _ _))

def sizeEvent {D : Type*} (a T : ℝ) (n : ℕ) : Set (Fin (n+1) → ℝ × D) :=
  {z | arrivalWeight (fun _ (_ : D) => 1) T n a z = 1}

private theorem weighted_exp {D : Type*} (g : ℝ → D → ℝ) (a T t h : ℝ) (n : ℕ)
    (z : Fin (n+1) → ℝ × D) :
    arrivalWeight (fun u x => Real.exp (t*g u x-h)) T n a z =
      (sizeEvent a T n).indicator (fun z => Real.exp (t*firstArrivalSum g n a z-h*n)) z := by
  induction n generalizing a with
  | zero =>
    by_cases u : T < a+(z 0).1 <;> simp [arrivalWeight,sizeEvent,firstArrivalSum,u]
  | succ n ih =>
    by_cases u : a+(z 0).1 ≤ T
    · let tail := fun i : Fin (n+1) => z i.succ
      have eqE : z ∈ sizeEvent a T (n+1) ↔ tail ∈ sizeEvent (a+(z 0).1) T n := by
        simp [sizeEvent,tail,arrivalWeight,u]
      rw [arrivalWeight,if_pos u,ih]
      by_cases hit : tail ∈ sizeEvent (a+(z 0).1) T n
      · rw [indicator_of_mem (eqE.mpr hit),indicator_of_mem hit,← Real.exp_add]
        simp only [firstArrivalSum,Nat.cast_succ,tail]
        congr 1
        ring
      · rw [indicator_of_not_mem (mt eqE.mp hit),indicator_of_not_mem hit,mul_zero]
    · have miss : z ∉ sizeEvent a T (n+1) := by simp [sizeEvent,arrivalWeight,u]
      rw [arrivalWeight,if_neg u,indicator_of_not_mem miss]

/-- Equality of finite measures for a bounded scalar criterion. The left law
retains only trajectories with n arrivals in the window. The right law gives
the corresponding Poisson mass to the sum over n i.i.d. uniform marked
locations. Thus every Borel test of the sum has the same answer. -/
theorem conditional_arrival_sum_law {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (a T : ℝ) (ha : a < T) (n : ℕ) (g : ℝ → D → ℝ)
    (mg : Measurable (Function.uncurry g)) (cg : ∀ x, Continuous fun u => g u x)
    (H : ℝ) (hg : ∀ u x, |g u x| ≤ H) :
    ((Measure.pi (fun _ : Fin (n+1) => (expMeasure 1).prod ν)).restrict (sizeEvent a T n)).map
      (firstArrivalSum g n a) =
    (ENNReal.ofReal (poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n) •
      Measure.pi (fun _ : Fin n => windowLocation ν a T)).map
        (fun z => ∑ i, g (z i).1 (z i).2) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  letI : IsProbabilityMeasure (cond volume (Ioc a T)) := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  letI : IsProbabilityMeasure (windowLocation ν a T) := by unfold windowLocation; infer_instance
  let p := poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n
  let A := @sizeEvent D a T n
  have mA : MeasurableSet A := (show Measurable (arrivalWeight (fun _ (_:D) => (1:ℝ)) T n a)
    from (measurable_arrivalWeight measurable_const T n).comp
      (measurable_const.prodMk measurable_id)) (measurableSet_singleton 1)
  have fin : IsFiniteMeasure (ENNReal.ofReal p • Measure.pi (fun _ : Fin n => windowLocation ν a T)) := by
    constructor
    simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  apply bounded_mgf_identifies _ _ _ _
    ((measurable_firstSum g mg n).comp (measurable_const.prodMk measurable_id))
    (Finset.measurable_sum _ (fun i _ => mg.comp (measurable_pi_apply i)))
    (firstSum_bound g H hg n a)
  funext t
  let h := |t| * H
  let q := fun u x => Real.exp (t*g u x-h)
  have mb : Measurable (Function.uncurry q) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul mg).sub measurable_const)
  have cb (x) : Continuous fun u => q u x := Real.continuous_exp.comp
    ((continuous_const.mul (cg x)).sub continuous_const)
  have b (u x) : |q u x| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    apply sub_nonpos.mpr
    exact (le_abs_self _).trans ((abs_mul t (g u x)).le.trans
      (mul_le_mul_of_nonneg_left (hg u x) (abs_nonneg t)))
  have eq := arrivals_match_uniform_window ν q mb cb b n a T ha
  have ef (z : Fin n → ℝ × D) : (∏ i, q (z i).1 (z i).2) =
      Real.exp (-(h*n))*Real.exp (t*∑ i, g (z i).1 (z i).2) := by
    simp only [q,← Real.exp_sum,← Real.exp_add,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    congr 1
    ring
  have el (z : Fin (n+1) → ℝ × D) : arrivalWeight q T n a z =
      Real.exp (-(h*n))*A.indicator (fun z => Real.exp (t*firstArrivalSum g n a z)) z := by
    rw [weighted_exp]
    by_cases hA : z ∈ A
    · rw [indicator_of_mem hA,indicator_of_mem hA,← Real.exp_add]
      congr 1; ring
    · rw [indicator_of_not_mem hA,indicator_of_not_mem hA,mul_zero]
  simp_rw [el,ef,integral_const_mul,integral_indicator mA] at eq
  have eq' := (mul_left_cancel₀ (Real.exp_ne_zero (-(h*n)))) (eq.trans (mul_left_comm _ _ _))
  simpa only [mgf,integral_smul_measure,ENNReal.toReal_ofReal poissonPMFReal_nonneg,smul_eq_mul] using eq'

end
end ExtremalQR.PointProcess
