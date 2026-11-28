import ExtremalQR.JointArrivalLaw

/-! The first arrival beyond a fixed window determines how many marks
enter its criterion. We recover the ordinary sum over those marks and
then remove the conditioning on the count. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

def markedArrivalTime {D : Type*} (z : ℕ → ℝ × D) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (z i).1

private theorem exists_exit_or_no_exit (s : ℕ → ℝ) (T : ℝ) :
    ∃ n : ℕ, T < s n ∨ ¬ ∃ j, T < s j := by
  by_cases h : ∃ j, T < s j
  · exact h.imp fun _ h => Or.inl h
  · exact ⟨0,Or.inr h⟩

/-- The first time index beyond T, with zero on a path that never exits. -/
def windowSize (s : ℕ → ℝ) (T : ℝ) : ℕ :=
  Nat.find (exists_exit_or_no_exit s T)

theorem measurable_windowSize {Ω : Type*} [MeasurableSpace Ω] (s : ℕ → Ω → ℝ)
    (ms : ∀ i, Measurable (s i)) (T : ℝ) :
    Measurable (fun w => windowSize (fun j => s j w) T) := by
  apply measurable_find (fun w => exists_exit_or_no_exit (fun j => s j w) T)
  intro n
  have hc : MeasurableSet {w | ¬ ∃ j, T < s j w} := by
    rw [show {w | ¬ ∃ j, T < s j w} = (⋃ j, {w | T < s j w})ᶜ by ext; simp]
    exact (MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (ms j)).compl
  exact (measurableSet_lt measurable_const (ms n)).union hc

theorem windowSize_eq {s : ℕ → ℝ} (T : ℝ) (h : ∃ j, T < s j) (n : ℕ) :
    windowSize s T = n ↔ T < s n ∧ ∀ j < n, s j ≤ T := by
  simp [windowSize,Nat.find_eq_iff,h,not_lt]

private theorem firstArrivalSum_path {D V : Type*} [AddCommMonoid V] (g : ℝ → D → V)
    (n : ℕ) (a : ℝ) (z : ℕ → ℝ × D) :
    firstArrivalSum g n a (fun i => z i.val) =
      ∑ i ∈ Finset.range n, g (a+markedArrivalTime z (i+1)) (z i).2 := by
  induction n generalizing a z with
  | zero => simp [firstArrivalSum]
  | succ n ih =>
    let tail := fun j : ℕ => z (j+1)
    have split (m : ℕ) : markedArrivalTime z (m+1) = (z 0).1 + markedArrivalTime tail m := by
      simp [markedArrivalTime,Finset.sum_range_succ',tail,add_comm]
    simp only [firstArrivalSum,Fin.val_zero,Fin.val_succ]
    rw [ih (a+(z 0).1) tail,Finset.sum_range_succ']
    rw [add_comm (g _ _)]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i _
      rw [split (i+1),← add_assoc]
    · simp [markedArrivalTime]

private theorem windowSize_event {D : Type*} (z : ℕ → ℝ × D) (T : ℝ) (hT : 0 ≤ T)
    (nn : ∀ i, 0 ≤ (z i).1) (exit : ∃ i, T < markedArrivalTime z (i+1)) (n : ℕ) :
    windowSize (fun i => markedArrivalTime z (i+1)) T = n ↔
      (fun i => z i.val) ∈ sizeEvent 0 T n := by
  have mono : Monotone (markedArrivalTime z) := monotone_nat_of_le_succ fun i => by
    simp only [markedArrivalTime,Finset.sum_range_succ,le_add_iff_nonneg_right]; exact nn i
  have calcW := arrivalWeight_path (fun _ (_ : D) => (1:ℝ)) 0 T hT n z nn
  change _ ↔ arrivalWeight _ T n 0 _ = 1
  rw [calcW,windowSize_eq T exit]
  simp only [Finset.prod_const_one,zero_add,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  change _ ↔ markedArrivalTime z n ≤ T ∧ T < markedArrivalTime z (n+1)
  constructor
  · rintro ⟨h,hb⟩
    refine ⟨?_,h⟩
    cases n with
    | zero => simpa [markedArrivalTime] using hT
    | succ n => exact hb n (Nat.lt_succ_self n)
  · rintro ⟨hb,h⟩
    exact ⟨h,fun j hj => (mono (Nat.succ_le_of_lt hj)).trans hb⟩

/-- The sum of the marked contributions from all arrivals up to T. -/
def stoppedArrivalSum {D V : Type*} [AddCommMonoid V] (g : ℝ → D → V) (T : ℝ)
    (z : ℕ → ℝ × D) : V :=
  ∑ i ∈ Finset.range (windowSize (fun j => markedArrivalTime z (j+1)) T),
    g (markedArrivalTime z (i+1)) (z i).2

/-- For nonnegative spacings, a weight that vanishes beyond T has only
finitely many nonzero arrival terms. Its full sum is the stopped sum. -/
theorem stopped_eq_infinite {D V : Type*} [NormedAddCommGroup V] (g : ℝ → D → V)
    (T : ℝ) (z : ℕ → ℝ × D) (nn : ∀ i, 0 ≤ (z i).1)
    (exit : ∃ i, T < markedArrivalTime z (i+1)) (off : ∀ t > T, ∀ x, g t x = 0) :
    stoppedArrivalSum g T z = ∑' i, g (markedArrivalTime z (i+1)) (z i).2 := by
  let S := fun i => markedArrivalTime z (i+1)
  let n := windowSize S T
  have crossed : T < S n := ((windowSize_eq T exit n).mp rfl).1
  have mono : Monotone (markedArrivalTime z) := monotone_nat_of_le_succ fun i => by
    simp only [markedArrivalTime,Finset.sum_range_succ,le_add_iff_nonneg_right]; exact nn i
  change (∑ i ∈ Finset.range n, g (S i) (z i).2) = _
  symm
  refine tsum_eq_sum fun i hi => off _ (crossed.trans_le ?_) _
  exact mono (Nat.succ_le_succ (le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))))

/-- Unit exponential spacings are strictly positive, and their partial
sums diverge, simultaneously on a set of probability one. -/
theorem marked_arrival_paths {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure D) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν) :
    ∀ᵐ w ∂P, (∀ i, 0 < (Z i w).1) ∧
      Tendsto (fun i => markedArrivalTime (fun j => Z j w) (i+1)) atTop atTop := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  have ml (i) : P.map (fun w => (Z i w).1) = expMeasure 1 := by
    change P.map (Prod.fst ∘ Z i) = _
    rw [← Measure.map_map measurable_fst (mZ i),law,Measure.map_fst_prod,measure_univ,one_smul]
  have pos (i) : ∀ᵐ w ∂P, 0 < (Z i w).1 := by
    apply ae_iff.mpr
    simp only [not_lt]
    change P ((fun w => (Z i w).1) ⁻¹' Iic 0) = 0
    rw [← Measure.map_apply (mZ i).fst measurableSet_Iic,ml,← measureReal_eq_zero_iff,← cdf_eq_real]
    simpa [exponentialCDFReal] using exponentialCDFReal_eq (r := 1) (by norm_num) 0
  have grow := Tightness.unit_exponential_arrivals _ (fun i => (mZ i).fst)
    (ind.comp (fun _ => Prod.fst) (fun _ => measurable_fst)) ml
  exact (ae_all_iff.mpr pos).and (grow.mono fun _ h => h.1)

/-- The joint law of bounded criterion sums on the actual exponential
arrivals in (4.6) is the Poisson mixture of their laws at independent
uniform times with the original mark distribution. -/
theorem stopped_arrival_law {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure D) [IsProbabilityMeasure ν] (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z P) (law : ∀ i, P.map (Z i) = (expMeasure 1).prod ν)
    (T : ℝ) (hT : 0 < T) (g : ℝ → D → V) (mg : Measurable (Function.uncurry g))
    (cg : ∀ x, Continuous fun u => g u x) (H : ℝ) (hg : ∀ u x, ‖g u x‖ ≤ H) :
    P.map (fun w => stoppedArrivalSum g T (fun i => Z i w)) =
      Measure.sum (fun n : ℕ =>
        (ENNReal.ofReal (poissonPMFReal ⟨T,hT.le⟩ n) •
          Measure.pi (fun _ : Fin n => windowLocation ν 0 T)).map
            (fun z => ∑ i, g (z i).1 (z i).2)) := by
  let S := fun n w => markedArrivalTime (fun i => Z i w) (n+1)
  let N := fun w => windowSize (fun n => S n w) T
  let A := fun n => {w | N w = n}
  let F := fun n w => ∑ i ∈ Finset.range n, g (S i w) (Z i w).2
  let W := fun w => F (N w) w
  have ms (n) : Measurable (S n) := Finset.measurable_sum _ fun i _ => (mZ i).fst
  have mN : Measurable N := measurable_windowSize S ms T
  have mA (n) : MeasurableSet (A n) := mN (measurableSet_singleton n)
  have mf (n) : Measurable (F n) := Finset.measurable_sum _ fun i _ => mg.comp ((ms i).prodMk (mZ i).snd)
  have mw : Measurable W :=
    (measurable_from_prod_countable (f := fun p : Ω × ℕ => F p.2 p.1) mf).comp (measurable_id.prodMk mN)
  have cover : (⋃ n, A n) = univ := iUnion_eq_univ_iff.mpr fun w => ⟨N w,rfl⟩
  have pair : Pairwise (Function.onFun Disjoint A) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.symm.trans hj)
  have parts : P = Measure.sum (fun n => P.restrict (A n)) := by
    rw [← Measure.restrict_iUnion pair mA,cover,Measure.restrict_univ]
  have paths := marked_arrival_paths P ν Z mZ ind law
  change P.map W = _
  calc
    _ = Measure.sum (fun n => (P.restrict (A n)).map W) := by
      conv_lhs => rw [parts]
      exact Measure.map_sum mw.aemeasurable
    _ = _ := by
      congr 1
      funext n
      let row := fun (w : Ω) (i : Fin (n+1)) => Z i.val w
      have mr : Measurable row := measurable_pi_lambda _ fun i => mZ i.val
      have mE : MeasurableSet (@sizeEvent D 0 T n) := (show Measurable
          (arrivalWeight (fun _ (_:D) => (1:ℝ)) T n 0) from
          (measurable_arrivalWeight measurable_const T n).comp (measurable_const.prodMk measurable_id))
          (measurableSet_singleton 1)
      have sets : A n =ᵐ[P] row ⁻¹' sizeEvent 0 T n := by
        filter_upwards [paths] with w hw
        exact propext (windowSize_event (fun i => Z i w) T hT.le (fun i => (hw.1 i).le)
          ((hw.2.eventually_gt_atTop T).exists) n)
      have val : W =ᵐ[P.restrict (A n)] (firstArrivalSum g n 0 ∘ row) := by
        filter_upwards [ae_restrict_mem (μ := P) (mA n)] with w hw
        change F (N w) w = _
        change N w = n at hw
        rw [hw]
        simpa only [F,S,Function.comp_apply,row,zero_add] using
          (firstArrivalSum_path g n 0 (fun i => Z i w)).symm
      have law' := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin (n+1) => (mZ i.val).aemeasurable)).mp
        (ind.precomp (Fin.val_injective (n := n+1)))
      change P.map row = _ at law'
      simp only [law] at law'
      have msu : Measurable (firstArrivalSum g n 0) :=
        (measurable_firstSum g mg n).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_congr val,Measure.restrict_congr_set sets,← Measure.map_map msu mr,
        ← Measure.restrict_map mr mE,law']
      simpa only [sub_zero] using conditional_joint_arrival_law ν 0 T hT n g mg cg H hg

end
end ExtremalQR.PointProcess
