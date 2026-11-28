import ExtremalQR.ExponentialCounts

/-! We inspect the exponential arrivals in a bounded interval. Conditional
on there being exactly (n) arrivals, a product of location weights has
the same expectation as for (n) independent uniform times with independent
marks. The formula keeps the event probability as a factor and includes the
case of an empty window. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace ExtremalQR.PointProcess
noncomputable section

private theorem split_iid_row {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {n : ℕ} (F : (Fin (n+1) → A) → ℝ) (mf : Measurable F)
    (hF : ∀ z, ‖F z‖ ≤ 1) :
    (∫ z, F z ∂Measure.pi (fun _ => μ)) =
      ∫ x, ∫ y, F (Fin.cons x y) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0).symm
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have I : Integrable (fun z => F (e z)) (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    (integrable_const (1:ℝ)).mono' (mf.comp e.measurable).aestronglyMeasurable (.of_forall fun z => hF _)
  rw [← hp.integral_comp' F, integral_prod _ I]
  simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.zero_succAbove,Fin.insertNth_zero,Equiv.coe_fn_mk,cast_eq]

/-- Starting at (a), take (n) arrivals at or before (T), multiplying
their weights, then require the next arrival to exceed (T). -/
def arrivalWeight {D : Type*} (q : ℝ → D → ℝ) (T : ℝ) :
    (n : ℕ) → ℝ → (Fin (n+1) → ℝ × D) → ℝ
  | 0, a, z => if T < a+(z 0).1 then 1 else 0
  | n+1, a, z => if a+(z 0).1 ≤ T then
      q (a+(z 0).1) (z 0).2 * arrivalWeight q T n (a+(z 0).1) (fun i => z i.succ)
    else 0

theorem measurable_arrivalWeight {D : Type*} [MeasurableSpace D] {q : ℝ → D → ℝ}
    (mq : Measurable (Function.uncurry q)) (T : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin (n+1) → ℝ × D) => arrivalWeight q T n p.1 p.2) := by
  induction n with
  | zero =>
    simp only [arrivalWeight]
    exact Measurable.ite (measurableSet_lt measurable_const
      (measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd).fst)) measurable_const measurable_const
  | succ n ih =>
    have m0 : Measurable (fun z : ℝ × (Fin (n+2) → ℝ × D) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have mt := measurable_fst.add m0.fst
    have tail : Measurable (fun z : ℝ × (Fin (n+2) → ℝ × D) => fun i : Fin (n+1) => z.2 i.succ) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_snd
    exact Measurable.ite (measurableSet_le mt measurable_const)
      ((mq.comp (mt.prodMk m0.snd)).mul (ih.comp (mt.prodMk tail))) measurable_const

theorem arrivalWeight_bound {D : Type*} (q : ℝ → D → ℝ) (T : ℝ)
    (bound : ∀ a x, |q a x| ≤ 1) (n : ℕ) (a : ℝ) (z : Fin (n+1) → ℝ × D) :
    ‖arrivalWeight q T n a z‖ ≤ 1 := by
  induction n generalizing a with
  | zero => by_cases h : T < a+(z 0).1 <;> simp [arrivalWeight,h]
  | succ n ih =>
    by_cases h : a+(z 0).1 ≤ T
    · rw [arrivalWeight,if_pos h,norm_mul]
      exact mul_le_one₀ (bound _ _) (norm_nonneg _) (ih _ _)
    · simp [arrivalWeight,h]

private theorem primitive_power (v : ℝ → ℝ) (hv : Continuous v) (T a : ℝ) (n : ℕ) :
    (∫ s in a..T, v s * (∫ x in s..T, v x)^n/(n.factorial : ℝ)) =
      (∫ x in a..T, v x)^(n+1)/(n+1).factorial := by
  let G := fun s : ℝ => ∫ x in s..T, v x
  have dG (s : ℝ) : HasDerivAt G (-v s) s :=
    intervalIntegral.integral_hasDerivAt_left (hv.intervalIntegrable _ _) (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  have d (s : ℝ) : HasDerivAt (fun u => -(G u)^(n+1)/(n+1).factorial)
      (v s*(G s)^n/n.factorial) s := by
    convert (((dG s).pow (n+1)).neg.div_const ((n+1).factorial:ℝ)) using 1
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_one_sub_one]
    field_simp
    ring
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun s => (dG s).continuousAt
  have ev := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := T)
    (fun s _ => d s) (((hv.mul (hc.pow n)).div_const _).intervalIntegrable _ _)
  simpa [G,neg_div] using ev

/-- Integrating the first holding time against the exponential density
reduces the remaining integral to a power of the integrated weight. -/
private theorem exponential_renewal_step (v : ℝ → ℝ) (hv : Continuous v) (T a : ℝ)
    (ha : a ≤ T) (n : ℕ) :
    (∫ x, if a+x ≤ T then v (a+x) * (Real.exp (-(T-(a+x))) *
       (∫ s in a+x..T, v s)^n/(n.factorial:ℝ)) else 0 ∂expMeasure 1) =
      Real.exp (-(T-a)) * (∫ s in a..T, v s)^(n+1)/(n+1).factorial := by
  rw [unit_exponential_integral]
  let F := fun u : ℝ => v u * (∫ s in u..T, v s)^n/(n.factorial:ℝ)
  have eq (x : ℝ) :
      (Ici (0:ℝ)).indicator (fun x => Real.exp (-x) *
        (if a+x ≤ T then v (a+x) * (Real.exp (-(T-(a+x))) *
          (∫ s in a+x..T, v s)^n/(n.factorial:ℝ)) else 0)) x =
        (Icc 0 (T-a)).indicator (fun x => Real.exp (-(T-a))*F (a+x)) x := by
    by_cases hx : 0 ≤ x <;> by_cases hab : a+x ≤ T
    · have exp_eq : Real.exp (-x)*Real.exp (-(T-(a+x))) = Real.exp (-(T-a)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [indicator_of_mem (show x ∈ Ici 0 from hx),if_pos hab,
        indicator_of_mem (show x ∈ Icc 0 (T-a) from ⟨hx,by linarith⟩),← exp_eq]
      dsimp only [F]
      ring
    · simp [hx,hab,show ¬x ≤ T-a by linarith]
    · simp [hx]
    · simp [hx]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr ha),intervalIntegral.integral_comp_add_left,
    add_zero,add_sub_cancel]
  dsimp only [F]
  rw [primitive_power v hv]
  ring

/-- The exact product-weight formula for a fixed number of marked arrivals.
The mark law may have atoms. Continuity is needed only in the time
coordinate for each mark. -/
theorem marked_arrival_window {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (q : ℝ → D → ℝ) (mq : Measurable (Function.uncurry q))
    (cq : ∀ x, Continuous fun a => q a x) (bq : ∀ a x, |q a x| ≤ 1)
    (n : ℕ) (a T : ℝ) (ha : a ≤ T) :
    (∫ z, arrivalWeight q T n a z ∂Measure.pi (fun _ => (expMeasure 1).prod ν)) =
      Real.exp (-(T-a)) * (∫ s in a..T, (∫ x, q s x ∂ν))^n/(n.factorial:ℝ) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  let μ := (expMeasure 1).prod ν
  let v := fun a => ∫ x, q a x ∂ν
  have mv (a) : Measurable (q a) := mq.comp (measurable_const.prodMk measurable_id)
  have cv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun i => (mv i).aestronglyMeasurable)
      (.of_forall fun i => .of_forall fun x => bq i x) (integrable_const _)
      (.of_forall fun x => (cq x).continuousAt)
  have mF (j s) : Measurable (arrivalWeight q T j s) :=
    (measurable_arrivalWeight mq T j).comp (measurable_const.prodMk measurable_id)
  induction n generalizing a with
  | zero =>
    rw [split_iid_row μ _ (mF 0 a) (arrivalWeight_bound q T bq 0 a)]
    simp only [arrivalWeight,Fin.cons_zero,integral_const,measureReal_univ_eq_one,one_smul,
      pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    change (∫ z, (fun x : ℝ => if T < a+x then (1:ℝ) else 0) z.1 ∂(expMeasure 1).prod ν) = _
    rw [integral_fun_fst (μ := expMeasure 1) (ν := ν) (fun x : ℝ => if T < a+x then (1:ℝ) else 0),measureReal_univ_eq_one,one_smul]
    have eq (x : ℝ) : (if T < a+x then (1:ℝ) else 0) = (Ioi (T-a)).indicator (fun _ => (1:ℝ)) x := by
      by_cases h : T < a+x
      · simp [h,show T-a < x by linarith]
      · simp [h,show ¬ T-a < x by linarith]
    simp_rw [eq]
    rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_one,exponential_survival (sub_nonneg.mpr ha)]
  | succ n ih =>
    rw [split_iid_row μ _ (mF (n+1) a) (arrivalWeight_bound q T bq (n+1) a)]
    let inner := fun z : ℝ × D => ∫ y, arrivalWeight q T (n+1) a (Fin.cons z y)
      ∂Measure.pi (fun _ => μ)
    change (∫ z, inner z ∂(expMeasure 1).prod ν) = _
    have minner : StronglyMeasurable inner := by
      let cons : ((ℝ × D) × (Fin (n+1) → ℝ × D)) → (Fin (n+2) → ℝ × D) := fun z => Fin.cons z.1 z.2
      have mc : Measurable cons := by
        apply measurable_pi_lambda
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [cons] using (measurable_fst : Measurable (fun z : (ℝ × D) × (Fin (n+1) → ℝ × D) => z.1))
        · simpa [cons] using ((measurable_pi_apply j).comp (measurable_snd (α := ℝ × D) (β := Fin (n+1) → ℝ × D)))
      exact ((mF (n+1) a).comp mc).stronglyMeasurable.integral_prod_right' 
    have binner (z : ℝ × D) : ‖inner z‖ ≤ 1 := by
      apply (norm_integral_le_integral_norm _).trans
      apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
        (ae_of_all _ fun y => arrivalWeight_bound q T bq (n+1) a (Fin.cons z y)))
      simp
    rw [integral_prod _ ((integrable_const (1:ℝ)).mono' minner.aestronglyMeasurable (.of_forall binner))]
    have eval (x : ℝ) : (∫ d, inner (x,d) ∂ν) =
        if a+x ≤ T then v (a+x)*(Real.exp (-(T-(a+x))) *
          (∫ s in a+x..T, v s)^n/(n.factorial:ℝ)) else 0 := by
      by_cases h : a+x ≤ T
      · simp only [inner,arrivalWeight,Fin.cons_zero,Fin.cons_succ,if_pos h,integral_const_mul]
        simp only [μ,v,ih (a+x) h,integral_mul_const]
      · simp [inner,arrivalWeight,h]
    simp_rw [eval]
    exact exponential_renewal_step v cv T a ha n

/-- Summing over the number of arrivals gives the exponential product
functional of the finite marked Poisson window. -/
theorem marked_arrival_series {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (q : ℝ → D → ℝ) (mq : Measurable (Function.uncurry q))
    (cq : ∀ x, Continuous fun a => q a x) (bq : ∀ a x, |q a x| ≤ 1)
    (a T : ℝ) (ha : a ≤ T) :
    HasSum (fun n : ℕ => ∫ z, arrivalWeight q T n a z ∂Measure.pi (fun _ => (expMeasure 1).prod ν))
      (Real.exp ((∫ s in a..T, ∫ x, q s x ∂ν) - (T-a))) := by
  let u := ∫ s in a..T, ∫ x, q s x ∂ν
  have h : HasSum (fun n : ℕ => u^n/(n.factorial:ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  rw [show (∫ s in a..T, ∫ x, q s x ∂ν)-(T-a) = -(T-a)+u by dsimp [u]; ring,Real.exp_add]
  apply (h.mul_left (Real.exp (-(T-a)))).congr_fun
  intro n
  rw [marked_arrival_window ν q mq cq bq n a T ha]
  dsimp only [u]
  ring

theorem weight_nonneg {D : Type*} (q : ℝ → D → ℝ) (hq : ∀ t x, 0 ≤ q t x) (T : ℝ)
    (n : ℕ) (a : ℝ) (z : Fin (n+1) → ℝ × D) : 0 ≤ arrivalWeight q T n a z := by
  induction n generalizing a with
  | zero => by_cases h : T < a+(z 0).1 <;> simp [arrivalWeight,h]
  | succ n ih =>
    by_cases h : a+(z 0).1 ≤ T
    · rw [arrivalWeight,if_pos h]
      exact mul_nonneg (hq _ _) (ih _ _)
    · simp [arrivalWeight,h]

/-- Under the paper's i.i.d. marked spacings, sum the disjoint cases for
the number of observations in the window. The expectation is the Poisson
product functional for every weight in [0,1] continuous in time. -/
theorem marked_arrival_functional {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    (q : ℝ → D → ℝ) (mq : Measurable (Function.uncurry q))
    (cq : ∀ x, Continuous fun a => q a x) (bq : ∀ t x, q t x ∈ Icc 0 1)
    (a T : ℝ) (ha : a ≤ T) :
    (∫ w, ∑' n : ℕ, arrivalWeight q T n a (fun i => Z i.val w) ∂P) =
      Real.exp ((∫ s in a..T, ∫ x, q s x ∂ν) - (T-a)) := by
  let μ := (expMeasure 1).prod ν
  let row := fun (n : ℕ) (w : Ω) (i : Fin (n+1)) => Z i.val w
  let G := fun n w => arrivalWeight q T n a (row n w)
  have b (s x) : |q s x| ≤ 1 := by simpa [abs_of_nonneg (bq s x).1] using (bq s x).2
  have mr (n) : Measurable (row n) := measurable_pi_lambda _ fun i => mZ _
  have mw (n) : Measurable (arrivalWeight q T n a) :=
    (measurable_arrivalWeight mq T n).comp (measurable_const.prodMk measurable_id)
  have img (n) : P.map (row n) = Measure.pi (fun _ => μ) := by
    have hi := ind.precomp (Fin.val_injective (n := n+1))
    have eq := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (n+1) => (mZ i.val).aemeasurable)).mp hi
    simpa [row,μ,law] using eq
  have rewrite_law (n) : (∫ w, G n w ∂P) =
      ∫ z, arrivalWeight q T n a z ∂Measure.pi (fun _ => μ) := by
    rw [← img n,integral_map (mr n).aemeasurable (mw n).aestronglyMeasurable]
  have sum := marked_arrival_series ν q mq cq b a T ha
  have sumG : HasSum (fun n => ∫ w, G n w ∂P) _ :=
    sum.congr_fun rewrite_law
  have iG (n) : Integrable (G n) P :=
    (integrable_const (1:ℝ)).mono' ((mw n).comp (mr n)).aestronglyMeasurable
      (.of_forall fun w => arrivalWeight_bound q T b n a (row n w))
  have eqnorm (n w) : ‖G n w‖ = G n w :=
    Real.norm_of_nonneg (weight_nonneg q (fun s x => (bq s x).1) T n a (row n w))
  have hn : Summable (fun n => ∫ w, ‖G n w‖ ∂P) := by simpa only [eqnorm] using sumG.summable
  exact (hasSum_integral_of_summable_integral_norm iG hn).unique sumG

/-- On a path with nonnegative waiting times, the recursive weight is exactly
the product over the first n marked arrival times on the event that the next
arrival is outside the window. -/
theorem arrivalWeight_path {D : Type*} (q : ℝ → D → ℝ) (a T : ℝ) (ha : a ≤ T)
    (n : ℕ) (z : ℕ → ℝ × D) (hz : ∀ i, 0 ≤ (z i).1) :
    let S := fun m => ∑ i ∈ Finset.range m, (z i).1
    arrivalWeight q T n a (fun i => z i.val) =
      if a+S n ≤ T ∧ T < a+S (n+1) then
        ∏ j ∈ Finset.range n, q (a+S (j+1)) (z j).2 else 0 := by
  dsimp only
  induction n generalizing z a with
  | zero => simp [arrivalWeight,ha]
  | succ n ih =>
    let tail := fun j : ℕ => z (j+1)
    have split (m : ℕ) : (∑ i ∈ Finset.range (m+1), (z i).1) =
        (z 0).1 + ∑ i ∈ Finset.range m, (tail i).1 := by
      rw [Finset.sum_range_succ']; simp [tail,add_comm]
    by_cases h : a+(z 0).1 ≤ T
    · have rec := ih (a+(z 0).1) h tail (fun i => hz _)
      simp only [arrivalWeight,Fin.val_zero,Fin.val_succ,if_pos h]
      change q (a+(z 0).1) (z 0).2 * arrivalWeight q T n (a+(z 0).1) (fun i => tail i.val) = _
      rw [rec,Finset.prod_range_succ']
      simp only [Finset.sum_range_one,split,← add_assoc,tail]
      split_ifs <;> ring
    · have hbad : ¬a + (∑ i ∈ Finset.range (n+1), (z i).1) ≤ T := by
        rw [split]
        have nn : 0 ≤ ∑ i ∈ Finset.range n, (tail i).1 := Finset.sum_nonneg fun i _ => hz _
        linarith
      simp [arrivalWeight,h,hbad]

end
end ExtremalQR.PointProcess
