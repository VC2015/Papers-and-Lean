import ExtremalQR.MarkedVoidWindow

/-! In the marked exponential process, estimates on finite windows must
refer to the actual arrivals. We transfer the exact finite-row calculation
to independent marked spacings and identify the event that a window is empty. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

private theorem uniform_prob {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] {a T : ℝ} (ha : a < T) : IsProbabilityMeasure (windowLocation ν a T) := by
  letI : IsProbabilityMeasure (cond volume (Ioc a T)) := cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne')
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  unfold windowLocation
  infer_instance

/-- The Poisson product formula on an actual sequence of marked exponential
arrivals, including pointwise limits such as the indicator of avoiding a
finite union of marked slabs. -/
theorem canonical_window_product {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    (q : ℝ → D → ℝ) (G : TimeWeightLimit q) (a T : ℝ) (ha : a < T) :
    (∫ w, ∑' n : ℕ, arrivalWeight q T n a (fun i => Z i.val w) ∂P) =
      Real.exp ((T-a)*((∫ z, q z.1 z.2 ∂windowLocation ν a T)-1)) := by
  letI := uniform_prob ν ha
  let H := fun n w => arrivalWeight q T n a (fun i => Z i.val w)
  let s := ∫ z, q z.1 z.2 ∂windowLocation ν a T
  have bq (u x) : q u x ∈ Icc 0 1 :=
    isClosed_Icc.mem_of_tendsto (G.limit u x) (.of_forall fun j => G.bounded j u x)
  have mq : Measurable (Function.uncurry q) :=
    measurable_of_tendsto_metrizable (fun j => G.measurable j) (tendsto_pi_nhds.mpr fun z => G.limit z.1 z.2)
  have integ (n) : Integrable (H n) P := (integrable_const (1:ℝ)).mono'
    (((measurable_arrivalWeight mq T n).comp (measurable_const.prodMk (measurable_pi_lambda _ fun i => mZ i.val))).aestronglyMeasurable)
    (.of_forall fun w => arrivalWeight_bound q T (fun u x => by
      simpa [abs_of_nonneg (bq u x).1] using (bq u x).2) n a _)
  have eq (n) : (∫ w, H n w ∂P) = Real.exp (-(T-a))*((T-a)*s)^n/n.factorial := by
    let row := fun (w : Ω) (i : Fin (n+1)) => Z i.val w
    have mr : Measurable row := measurable_pi_lambda _ fun i => mZ i.val
    have mw : Measurable (arrivalWeight q T n a) :=
      (measurable_arrivalWeight mq T n).comp (measurable_const.prodMk measurable_id)
    have law' := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (n+1) => (mZ i.val).aemeasurable)).mp
      (ind.precomp (Fin.val_injective (n := n+1)))
    change P.map row = _ at law'
    simp only [law] at law'
    change (∫ w, arrivalWeight q T n a (row w) ∂P) = _
    rw [← integral_map mr.aemeasurable mw.aestronglyMeasurable,law',match_window_weight_limit ν q G n a T ha]
    let M : Fin n → MeasureSpace (ℝ × D) := fun _ => ⟨windowLocation ν a T⟩
    have prod := @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ × D)
      (fun _ z => q z.1 z.2) M (fun _ => by change SigmaFinite (windowLocation ν a T); infer_instance)
    change (∫ z : Fin n → ℝ × D, ∏ i, q (z i).1 (z i).2 ∂Measure.pi (fun _ => windowLocation ν a T)) =
      ∏ _i : Fin n, s at prod
    rw [prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin,poissonPMFReal,NNReal.coe_mk,mul_pow]
    ring
  have hs : HasSum (fun n : ℕ => ((T-a)*s)^n/(n.factorial:ℝ)) (Real.exp ((T-a)*s)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have total : HasSum (fun n => ∫ w, H n w ∂P) (Real.exp ((T-a)*(s-1))) := by
    rw [show (T-a)*(s-1) = -(T-a)+(T-a)*s by ring,Real.exp_add]
    apply (hs.mul_left _).congr_fun
    intro n
    rw [eq]; ring
  have nonneg (n w) : 0 ≤ H n w := weight_nonneg q (fun u x => (bq u x).1) T n a _
  have sn : Summable fun n => ∫ w, ‖H n w‖ ∂P := by
    simpa only [Real.norm_of_nonneg (nonneg _ _)] using total.summable
  exact (hasSum_integral_of_summable_integral_norm integ sn).unique total

private theorem path_void {D : Type*} (B : Set (ℝ × D)) (T : ℝ) (hT : 0 ≤ T)
    (z : ℕ → ℝ × D) (nn : ∀ i, 0 ≤ (z i).1)
    (diverges : Tendsto (fun n => ∑ i ∈ Finset.range (n+1), (z i).1) atTop atTop) :
    let S := fun n => ∑ i ∈ Finset.range n, (z i).1
    (∑' n : ℕ, arrivalWeight (fun t x => if (t,x) ∈ B then 0 else 1) T n 0 (fun i => z i.val)) =
      if ∀ i, S (i+1) ≤ T → (S (i+1),(z i).2) ∉ B then 1 else 0 := by
  classical
  let S := fun n => ∑ i ∈ Finset.range n, (z i).1
  have mono : Monotone S := monotone_nat_of_le_succ fun n => by
    dsimp [S]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (nn n)
  have cross : ∃ n, T < S (n+1) := (diverges.eventually_gt_atTop T).exists
  let m := Nat.find cross
  have after : T < S (m+1) := Nat.find_spec cross
  have before : S m ≤ T := by
    cases eq : m with
    | zero => simpa [S] using hT
    | succ j =>
      have lt : j < Nat.find cross := by change j < m; omega
      exact le_of_not_gt (Nat.find_min cross lt)
  have heq (j) : arrivalWeight (fun t x => if (t,x) ∈ B then 0 else 1) T j 0 (fun i => z i.val) =
      if S j ≤ T ∧ T < S (j+1) then
        ∏ i ∈ Finset.range j, (if (S (i+1),(z i).2) ∈ B then (0:ℝ) else 1) else 0 := by
    simpa only [zero_add,S] using arrivalWeight_path (fun t x => if (t,x) ∈ B then (0:ℝ) else 1) 0 T hT j z nn
  dsimp only
  rw [tsum_eq_single m (fun j hj => ?_), heq,if_pos ⟨before,after⟩]
  · change _ = if ∀ i, S (i+1) ≤ T → (S (i+1),(z i).2) ∉ B then _ else _
    by_cases miss : ∀ i, S (i+1) ≤ T → (S (i+1),(z i).2) ∉ B
    · rw [if_pos miss]
      exact Finset.prod_eq_one fun i hi => if_neg (miss i ((mono (Finset.mem_range.mp hi)).trans before))
    · rw [if_neg miss]
      push_neg at miss
      obtain ⟨i,ht,hit⟩ := miss
      have ilt : i < m := by
        by_contra! h
        exact (not_le_of_gt after) ((mono (Nat.succ_le_succ h)).trans ht)
      exact Finset.prod_eq_zero (Finset.mem_range.mpr ilt) (if_pos hit)
  · rw [heq,if_neg]
    intro h
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact (not_le_of_gt h.2) ((mono (Nat.succ_le_of_lt hlt)).trans before)
    · exact (not_le_of_gt after) ((mono (Nat.succ_le_of_lt hgt)).trans h.1)

/-- The probability of observing no marked exponential arrival in B before
T equals the Poisson void probability with the actual time-and-mark
intensity. Marks may be discrete; the weight hypothesis includes the
half-open slabs used in Lemma 9.5 and finite unions of them. -/
theorem canonical_marked_void {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    (B : Set (ℝ × D)) (mB : MeasurableSet B)
    (G : TimeWeightLimit (fun t x => if (t,x) ∈ B then (0:ℝ) else 1))
    (T : ℝ) (hT : 0 < T) :
    let S := fun n w => ∑ i ∈ Finset.range n, (Z i w).1
    P.real {w | ∀ i, S (i+1) w ≤ T → (S (i+1) w,(Z i w).2) ∉ B} =
      Real.exp (-(T*(windowLocation ν 0 T).real B)) := by
  classical
  intro S
  let A := {w | ∀ i, S (i+1) w ≤ T → (S (i+1) w,(Z i w).2) ∉ B}
  let q := fun (t : ℝ) (d : D) => if (t,d) ∈ B then (0:ℝ) else 1
  have mS (n) : Measurable (S n) := Finset.measurable_sum _ fun i _ => (mZ i).fst
  have mA : MeasurableSet A := by
    have eq : A = ⋂ i : ℕ, {w | T < S (i+1) w} ∪ {w | (S (i+1) w,(Z i w).2) ∉ B} := by
      ext w
      simp only [A,mem_setOf_eq,mem_iUnion,mem_iInter,mem_union,← not_le]
      exact forall_congr' fun i => imp_iff_not_or
    rw [eq]
    exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (mS _)).union
      ((mB.preimage ((mS _).prodMk (mZ i).snd)).compl)
  have indX : iIndepFun (fun i w => (Z i w).1) P := ind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have mlaw (i) : P.map (fun w => (Z i w).1) = expMeasure 1 := by
    change P.map (Prod.fst ∘ Z i) = _
    rw [← Measure.map_map measurable_fst (mZ i),law,Measure.map_fst_prod,measure_univ,one_smul]
  have pos (i) : ∀ᵐ w ∂P, 0 ≤ (Z i w).1 := by
    letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
    have zero : P ((fun w => (Z i w).1) ⁻¹' Iic 0) = 0 := by
      rw [← Measure.map_apply (mZ i).fst measurableSet_Iic,mlaw,← measureReal_eq_zero_iff,← cdf_eq_real]
      simpa [exponentialCDFReal] using exponentialCDFReal_eq (r := 1) (by norm_num) 0
    exact ae_iff.mpr (measure_mono_null (fun w h => le_of_lt (lt_of_not_ge h)) zero)
  have dvg := Tightness.unit_exponential_arrivals _ (fun i => (mZ i).fst) indX mlaw
  have path : (fun w => A.indicator (fun _ => (1:ℝ)) w) =ᵐ[P]
      fun w => ∑' n, arrivalWeight q T n 0 (fun i => Z i.val w) := by
    filter_upwards [ae_all_iff.mpr pos,dvg] with w hw hdiv
    simpa only [q,A,indicator_apply,mem_setOf_eq,S] using
      (path_void B T hT.le (fun i => Z i w) hw hdiv.1).symm
  have ref : (∫ z, q z.1 z.2 ∂windowLocation ν 0 T) = 1-(windowLocation ν 0 T).real B := by
    letI := uniform_prob ν hT
    have eq (z : ℝ × D) : q z.1 z.2 = Bᶜ.indicator (fun _ => (1:ℝ)) z := by
      by_cases h : z ∈ B <;> simp [q,h]
    simp_rw [eq]
    rw [integral_indicator_const _ mB.compl,smul_eq_mul,mul_one,measureReal_compl mB,measureReal_univ_eq_one]
  change P.real A = _
  rw [← integral_indicator_one mA]
  change (∫ w, A.indicator (fun _ => (1:ℝ)) w ∂P) = _
  rw [integral_congr_ae path,canonical_window_product P ν Z mZ ind law q G 0 T hT,ref]
  congr 1
  ring

end
end ExtremalQR.PointProcess
