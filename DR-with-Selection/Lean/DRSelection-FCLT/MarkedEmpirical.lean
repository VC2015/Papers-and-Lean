import EmpiricalFourth
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Fourth-moment control for actual marked empirical threshold increments.
Throughout, a single mark is a measurable function of its observation, so
outcome, covariates and selection status may be dependent within a row. -/
open ProbabilityTheory MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace DRSelection.Empirical
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A single centered cell contribution, with its population mean removed. -/
noncomputable def centeredCell (A : Set S) (mark : S → ℝ) (s : S) :=
  A.indicator mark s - ∫ z, A.indicator mark z ∂μ

/-- The normalized empirical increment. Using an interval for A makes this
the increment of the marked threshold process at its two endpoints. -/
noncomputable def cellProcess (A : Set S) (mark : S → ℝ) (Z : ℕ → Ω → S) (n : ℕ) (w : Ω) :=
  partialSum (fun i z => centeredCell μ A mark (Z i z)) n w / Real.sqrt n

theorem singleMoments (A : Set S) (hA : MeasurableSet A) (mark : S → ℝ)
    (hm : Measurable mark) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s, |mark s| ≤ M) :
    let C := centeredCell μ A mark
    (∀ s, |C s| ≤ 2*M) ∧ (∫ s, C s ∂μ) = 0 ∧
    (∫ s, (C s)^2 ∂μ) ≤ M^2*μ.real A ∧
    (∫ s, (C s)^4 ∂μ) ≤ 4*M^4*μ.real A := by
  let F := A.indicator mark
  let a := ∫ s, F s ∂μ
  let C := centeredCell μ A mark
  have hbF (s : S) : |F s| ≤ M := by
    by_cases h : s ∈ A
    · simpa [F,h] using hb s
    · simpa [F,h] using hM
  have fm : Measurable F := hm.indicator hA
  have iF : Integrable F μ := (integrable_const M).mono' fm.aestronglyMeasurable (ae_of_all _ hbF)
  have habs : |a| ≤ M := by
    apply (abs_integral_le_integral_abs).trans
    simpa using integral_mono (μ:=μ) iF.abs (integrable_const M) hbF
  have cb (s : S) : |C s| ≤ 2*M :=
    (abs_sub (F s) a).trans (by linarith [hbF s])
  have cm : Measurable C := fm.sub measurable_const
  have iC (k : ℕ) : Integrable (fun s => C s^k) μ :=
    (integrable_const ((2*M)^k)).mono' (cm.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs,abs_pow] using (pow_le_pow_left₀ (abs_nonneg _) (cb s) k))
  have iF2 : Integrable (fun s => F s^2) μ :=
    (integrable_const (M^2)).mono' (fm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs,abs_pow] using (pow_le_pow_left₀ (abs_nonneg _) (hbF s) 2))
  have mean0 : (∫ s, C s ∂μ) = 0 := by
    change (∫ s, F s-a ∂μ) = _
    rw [integral_sub iF (integrable_const a)]
    simp [a]
  have v : (∫ s, C s^2 ∂μ) ≤ ∫ s, F s^2 ∂μ := by
    have e (s : S) : C s^2 = F s^2 - (2*a)*F s + a^2 := by change (F s-a)^2 = _; ring
    simp_rw [e]
    erw [integral_add (iF2.sub (iF.const_mul _)) (integrable_const _),
      integral_sub iF2 (iF.const_mul _),integral_const_mul]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    change _ - 2*a*a+a^2 ≤ _
    nlinarith [sq_nonneg a]
  have vbound : (∫ s, F s^2 ∂μ) ≤ M^2*μ.real A := by
    have pt (s : S) : F s^2 ≤ A.indicator (fun _ => M^2) s := by
      by_cases h : s ∈ A
      · simpa only [F,indicator_of_mem h,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb s) 2
      · simp [F,h]
    have cmp := integral_mono iF2 ((integrable_const _).indicator hA) pt
    rwa [integral_indicator_const _ hA,smul_eq_mul,mul_comm] at cmp
  have fourth : (∫ s, C s^4 ∂μ) ≤ (2*M)^2 * (∫ s, C s^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono (iC 4) ((iC 2).const_mul _)
    intro s
    have sqb := pow_le_pow_left₀ (abs_nonneg _) (cb s) 2
    rw [sq_abs] at sqb
    change C s^4 ≤ (2*M)^2*C s^2
    nlinarith [mul_nonneg (sub_nonneg.mpr sqb) (sq_nonneg (C s))]
  refine ⟨cb,mean0,v.trans vbound,fourth.trans ?_⟩
  calc
    _ ≤ (2*M)^2*(M^2*μ.real A) := mul_le_mul_of_nonneg_left (v.trans vbound) (sq_nonneg _)
    _ = _ := by ring

/-- The normalized fourth moment contains a single-row term of order p/n
and a paired-row term of order p², where p is the cell mass. -/
theorem marked_fourth_moment (A : Set S) (hA : MeasurableSet A) (mark : S → ℝ)
    (hm : Measurable mark) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ s, |mark s| ≤ M)
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) {n : ℕ} (hn : 0 < n) :
    (∫ w, cellProcess μ A mark Z n w ^ 4 ∂P) ≤
      M^4*(4*μ.real A/n + 3*(μ.real A)^2) := by
  let C := centeredCell μ A mark
  let X := fun i w => C (Z i w)
  have cm : Measurable C := (hm.indicator hA).sub measurable_const
  have hi : iIndepFun X P := indep.comp (fun _ => C) (fun _ => cm)
  obtain ⟨bound,zero,vle,mle⟩ := singleMoments μ A hA mark hm hM hb
  have exp (g : S → ℝ) (hg : Measurable g) (i : ℕ) : (∫ w, g (Z i w) ∂P) = ∫ s, g s ∂μ := by
    rw [← law i, integral_map (hZ i).aemeasurable hg.aestronglyMeasurable]
  let v := ∫ s, C s^2 ∂μ
  let m := ∫ s, C s^4 ∂μ
  have moments := sum_moments (P:=P) (X:=X) (fun i => cm.comp (hZ i)) hi
    (fun i w => bound (Z i w)) (fun i => (exp C cm i).trans zero)
    (fun i => exp (fun s => C s^2) (cm.pow_const 2) i)
    (fun i => exp (fun s => C s^4) (cm.pow_const 4) i) n
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnorm : (Real.sqrt n)^4 = (n:ℝ)^2 := by rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hnp.le]
  change (∫ w, (partialSum X n w / Real.sqrt n)^4 ∂P) ≤ _
  simp only [div_pow,integral_div,hnorm]
  rw [moments.2]
  change ((n:ℝ)*m+3*n*(n-1)*v^2)/n^2 ≤ _
  have v0 : 0 ≤ v := integral_nonneg (fun _ => sq_nonneg _)
  have v2 : v^2 ≤ (M^2*μ.real A)^2 := pow_le_pow_left₀ v0 vle 2
  apply (div_le_iff₀ (sq_pos_of_pos hnp)).2
  change m ≤ 4*M^4*μ.real A at mle
  calc
    _ ≤ n*(4*M^4*μ.real A) +3*(n:ℝ)^2*(M^2*μ.real A)^2 := by
      nlinarith only [mul_nonneg hnp.le (sub_nonneg.mpr mle),
        mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr v2),mul_nonneg hnp.le (sq_nonneg v)]
    _ = _ := by field_simp [hnp.ne']; ring

/-- On a finite grid of disjoint cells of probability at most q, the maximum
increment obeys a bound independent of the number of grid cells. Marks may
differ across cells, provided they share the same envelope M. -/
theorem grid_max_probability {ι : Type*} [Fintype ι] (A : ι → Set S)
    (hmA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (mark : ι → S → ℝ) (hm : ∀ j, Measurable (mark j)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ j s, |mark j s| ≤ M) {q : ℝ} (hq : 0 ≤ q) (hp : ∀ j, μ.real (A j) ≤ q)
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    P.real {w | ∃ j, ε ≤ |cellProcess μ (A j) (mark j) Z n w|} ≤
      M^4*(4/n+3*q)/ε^4 := by
  classical
  let G := fun j => cellProcess μ (A j) (mark j) Z n
  have tail (j : ι) : ε^4 * P.real {w | ε ≤ |G j w|} ≤
      M^4*(4*μ.real (A j)/n + 3*(μ.real (A j))^2) := by
    have bound := (singleMoments μ (A j) (hmA j) (mark j) (hm j) hM (hb j)).1
    have cmeas : Measurable (centeredCell μ (A j) (mark j)) :=
      ((hm j).indicator (hmA j)).sub measurable_const
    have gmeas : Measurable (G j) :=
      (Finset.measurable_sum _ (fun i (_ : i ∈ Finset.range n) => cmeas.comp (hZ i))).div_const _
    have bg (w : Ω) : |G j w| ≤ ((n:ℝ)*(2*M))/Real.sqrt n := by
      change |(∑ i ∈ Finset.range n, centeredCell μ (A j) (mark j) (Z i w))/Real.sqrt n| ≤ _
      rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => bound (Z i w))).trans_eq (by simp))
    have ig : Integrable (fun w => G j w^4) P :=
      (integrable_const _).mono' (gmeas.pow_const 4).aestronglyMeasurable
        (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs,abs_pow] using
          (pow_le_pow_left₀ (abs_nonneg _) (bg w) 4))
    have incl : {w | ε ≤ |G j w|} ⊆ {w | ε^4 ≤ G j w^4} := by
      intro w hw
      simpa only [mem_setOf_eq,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_abs] using
        (pow_le_pow_left₀ hε.le hw 4)
    have mk := mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun w => G j w^4)
      (ae_of_all _ fun _ => by positivity) ig (ε^4)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono incl) (pow_nonneg hε.le _)).trans
      (mk.trans (marked_fourth_moment μ (A j) (hmA j) (mark j) (hm j) hM (hb j) Z hZ indep law hn))
  have total : (∑ j, μ.real (A j)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hd hmA]
    simpa [measureReal_def] using measureReal_mono (μ:=μ) (subset_univ (⋃ j, A j))
  apply (le_div_iff₀ (pow_pos hε _)).2
  rw [mul_comm]
  have decomp : {w | ∃ j, ε ≤ |G j w|} = ⋃ j, {w | ε ≤ |G j w|} := by ext; simp
  change ε^4 * P.real {w | ∃ j, ε ≤ |G j w|} ≤ _
  rw [decomp]
  calc
    _ ≤ ε^4 * ∑ j, P.real {w | ε ≤ |G j w|} :=
        mul_le_mul_of_nonneg_left (measureReal_iUnion_fintype_le _) (pow_nonneg hε.le _)
    _ ≤ ∑ j, M^4*(4*μ.real (A j)/n+3*(μ.real (A j))^2) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => tail j
    _ ≤ ∑ j, (M^4*(4/n+3*q))*μ.real (A j) := by
        apply Finset.sum_le_sum
        intro j _
        have b := mul_le_mul_of_nonneg_left (hp j) (measureReal_nonneg (μ:=μ) (s:=A j))
        calc
          _ ≤ M^4*(4*μ.real (A j)/n+3*(q*μ.real (A j))) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [b]) (by positivity)
          _ = _ := by ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_of_le_one_right _ total
        positivity

end DRSelection.Empirical
