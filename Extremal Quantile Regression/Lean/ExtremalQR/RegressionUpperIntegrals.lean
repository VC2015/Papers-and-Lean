import ExtremalQR.RegressionChartIntegrals
import ExtremalQR.ChartLowerTail
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical BoundedContinuousFunction
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

private theorem test_integral_bad_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (x y : Ω → ℝ) (mx : Measurable x) (my : Measurable y)
    (E : Set Ω) (mE : MeasurableSet E) (same : ∀ w ∉ E, x w = y w)
    (M : ℝ) (bx : ∀ w, |x w| ≤ M) (by' : ∀ w, |y w| ≤ M) :
    |(∫ w, x w ∂P) - ∫ w, y w ∂P| ≤ P.real E*(2*M) := by
  have ix := (integrable_const (μ := P) M).mono' mx.aestronglyMeasurable (.of_forall bx)
  have iy := (integrable_const (μ := P) M).mono' my.aestronglyMeasurable (.of_forall by')
  rw [← integral_sub ix iy,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← smul_eq_mul,← integral_indicator_const _ mE]
  apply integral_mono (ix.sub iy).norm ((integrable_const _).indicator mE)
  intro w
  by_cases hw : w ∈ E
  · rw [indicator_of_mem hw]
    change |x w - y w| ≤ 2*M
    exact (abs_sub _ _).trans (by linarith [bx w,by' w])
  · simp [hw,same w hw]

set_option maxHeartbeats 900000 in
/-- Continuous vector weights vanishing above an upper chart threshold.
The lower endpoint of the response domain is included in the sample sum. -/
theorem regression_upper_integrals_of_void {Ω Ω' D V : Type*} [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    ∀ (u : ℝ) (g : ℝ × D → V), Continuous g → (∀ z : ℝ × D, A.shape u < z.1 → g z = 0) →
    (∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, (a i).hi ≤ u) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), Tendsto (fun n => P.real (chunkVoid
          (fun i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))) 0 n)) atTop
          (𝓝 (Real.exp (-(∑ j ∈ S, (a j).mass μ K))))) →
    ∀ f : V →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i) g (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  classical
  intro cut norm u g cg upper sampling f
  let T := (max H 0+1)*Real.exp u
  have posT : 0 < T := by dsimp [T]; positivity
  have cap (x) : K x*Real.exp u ≤ T := mul_le_mul_of_nonneg_right
    (by linarith [((le_abs_self _).trans (bounded x)).trans (le_max_left H 0)]) (Real.exp_pos _).le
  let time := fun i w => markedArrivalTime (fun j => Y j w) (i+1)
  have mt (i) : Measurable (time i) := Finset.measurable_sum _ fun j _ => (mY j).fst
  let N := fun w => windowSize (fun i => time i w) T
  have mN : Measurable N := measurable_windowSize time mt T
  let obs := fun i w => (A.shape (Real.log (time i w/K (Y i w).2)),(Y i w).2)
  have mo (i) : Measurable (obs i) := (A.continuous.measurable.comp
    ((mt i).div (mK.comp (mY i).snd)).log).prodMk (mY i).snd
  have mobs (n i) : Measurable (norm n ∘ Z i) :=
    (((measurable_fst.sub_const _).div_const _).prodMk measurable_snd).comp (marg i).measurable
  have stopEq (s : ℝ × D → V) (off : ∀ z : ℝ × D, A.shape u < z.1 → s z = 0) :
      ∀ᵐ w ∂ R, windowSum obs s (w,N w) = ∑' i, s (obs i w) := by
    filter_upwards [marked_arrival_paths R μ Y mY indY law] with w hw
    apply stopped_eq_infinite (fun t x => s (A.shape (Real.log (t/K x)),x)) T (fun i => Y i w)
      (fun j => (hw.1 j).le) (hw.2.eventually_gt_atTop T).exists
    intro t ht x
    apply off
    apply A.mono
    apply (Real.lt_log_iff_exp_lt (div_pos (posT.trans ht) (pK x))).mpr
    apply (lt_div_iff₀ (pK x)).mpr
    simpa only [mul_comm] using (cap x).trans_lt ht
  let W := fun l => Ioc (A.shape l) (A.shape u) ×ˢ (univ : Set D)
  let X := fun n (s : ℝ × D → V) w => f (windowSum (fun i => norm n ∘ Z i) s (w,n))
  let Y' := fun (s : ℝ × D → V) w => f (∑' i, s (obs i w))
  have mw (l) : MeasurableSet (W l) := measurableSet_Ioc.prod MeasurableSet.univ
  have mtarg (l) : AEStronglyMeasurable (Y' ((W l).indicator g)) R := by
    have eq := stopEq ((W l).indicator g) (fun _ hz => indicator_of_not_mem (fun hw => (not_le_of_gt hz) hw.1.2) _)
    exact (f.continuous.measurable.comp ((measurable_windowSum mo (cg.measurable.indicator (mw l))).comp
      (measurable_id.prodMk mN))).aestronglyMeasurable.congr (eq.mono fun _ hh => congrArg f hh)
  have targ : Tendsto (fun l => ∫ w, Y' ((W l).indicator g) w ∂ R) atBot
      (𝓝 (∫ w, Y' g w ∂ R)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) (.of_forall mtarg)
      (.of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _) (integrable_const _)
    filter_upwards [arrival_lower_chart_eventually R μ Y mY indY law K pK H (fun x => (le_abs_self _).trans (bounded x))] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with l hl
    apply congrArg f
    apply tsum_congr
    intro i
    by_cases hit : (obs i w).1 ≤ A.shape u
    · exact (indicator_of_mem (show obs i w ∈ W l from ⟨⟨A.mono (hl i),hit⟩,trivial⟩) g).symm
    · rw [upper _ (lt_of_not_ge hit),indicator_of_not_mem (fun hh => hit hh.1.2)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let a := ε/(4*(2*‖f‖+1))
  have ha : 0 < a := div_pos he (by positivity)
  have budget : a*(2*‖f‖+1) = ε/4 := by dsimp [a]; field_simp; ring
  have low := sample_lower_chart_negligible P ν Z marg μ G mG conditional A r q hq K H bounded r1 a ha
  obtain ⟨l,hl,small,near⟩ := ((eventually_lt_atBot u).and (low.and
    (Metric.tendsto_nhds.mp targ (ε/3) (by positivity)))).exists
  have win := regression_chart_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK R Y mY indY law l u hl g cg sampling f
  filter_upwards [small,Metric.tendsto_nhds.mp win (ε/3) (by positivity)] with n pn mid
  let E := {w | ∃ i < n, (norm n (Z i w)).1 ≤ A.shape l}
  have mE : MeasurableSet E := by
    simp only [E,setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    by_cases hi : i < n
    · simpa only [hi,true_and] using (measurableSet_le (mobs n i).fst (measurable_const (a := A.shape l)))
    · simp [hi]
  have mx (s : ℝ × D → V) (ms : Measurable s) : Measurable (X n s) :=
    f.continuous.measurable.comp ((measurable_windowSum (mobs n) ms).comp (measurable_id.prodMk measurable_const))
  have err := test_integral_bad_event P (X n g) (X n ((W l).indicator g)) (mx _ cg.measurable)
    (mx _ (cg.measurable.indicator (mw l))) E mE (fun w hn => by
      apply congrArg f
      apply Finset.sum_congr rfl
      intro i hi
      let z := norm n (Z i w)
      have lb : A.shape l < z.1 := lt_of_not_ge fun h => hn ⟨i,Finset.mem_range.mp hi,h⟩
      by_cases ub : z.1 ≤ A.shape u
      · exact (indicator_of_mem (show z ∈ W l from ⟨⟨lb,ub⟩,trivial⟩) g).symm
      · exact (upper z (lt_of_not_ge ub)).trans (indicator_of_not_mem (fun hh => ub hh.1.2) g).symm)
    ‖f‖ (fun _ => f.norm_coe_le_norm _) (fun _ => f.norm_coe_le_norm _)
  have bound : P.real E*(2*‖f‖) ≤ ε/4 := budget ▸ mul_le_mul pn.le (by linarith) (by positivity) ha.le
  let x := fun s => ∫ w, X n s w ∂P
  let y := fun s => ∫ w, Y' s w ∂ R
  change dist (x g) (y g) < ε
  change dist (x _) (y _) < ε/3 at mid
  change dist (y _) (y g) < ε/3 at near
  have tri := dist_triangle4 (x g) (x ((W l).indicator g)) (y ((W l).indicator g)) (y g)
  have first : |x g-x ((W l).indicator g)| ≤ ε/4 := err.trans bound
  simp only [Real.dist_eq] at mid near tri ⊢
  linarith only [tri,first,near,mid,he]

theorem regression_upper_integrals {Ω Ω' D V : Type*} [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    ∀ (u : ℝ) (g : ℝ × D → V), Continuous g → (∀ z : ℝ × D, A.shape u < z.1 → g z = 0) →
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, (a i).hi ≤ u) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), MeyerConditions P
          (fun n i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))))) →
    ∀ f : V →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i) g (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro cut norm u g cg upper sampling
  apply regression_upper_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK R Y mY indY law u g cg upper 
  intro m a ok dis S
  exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
    (fun _ _ _ _ ne => dis ne) (sampling.imp_right fun hs => ⟨hs.1,hs.2 m a ok dis S⟩)

end
end ExtremalQR.PointProcess
