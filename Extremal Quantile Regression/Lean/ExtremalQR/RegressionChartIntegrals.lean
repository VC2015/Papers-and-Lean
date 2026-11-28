import ExtremalQR.ChartIntegralLimit
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical BoundedContinuousFunction
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

set_option maxHeartbeats 900000 in
theorem regression_chart_integrals_of_void {Ω Ω' D V : Type*} [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    ∀ (l u : ℝ), l < u → ∀ g : ℝ × D → V, Continuous g →
    (∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, (a i).hi ≤ u) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), Tendsto (fun n => P.real (chunkVoid
          (fun i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))) 0 n)) atTop
          (𝓝 (Real.exp (-(∑ j ∈ S, (a j).mass μ K))))) →
    let W := Ioc (A.shape l) (A.shape u) ×ˢ (univ : Set D)
    ∀ f : V →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i)
      (W.indicator g) (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, W.indicator g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  classical
  intro cut norm l u lu g cg sampling W f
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
  have stopW := stopEq (W.indicator g) (fun _ hz => indicator_of_not_mem (fun hw => (not_le_of_gt hz) hw.1.2) _)
  rw [← integral_congr_ae (stopW.mono (fun _ hh => congrArg f hh))]
  let b : MarkedBand D := ⟨u,some l,fun a ha => by cases ha; exact lu.le,univ,MeasurableSet.univ⟩
  have reg (h : ℝ → ℝ) : b.region h = Ioc (h l) (h u) ×ˢ univ := by
    ext z
    simp [b,MarkedBand.region,Set.mem_prod,Set.mem_Ioc,and_comm]
  let I := b.mass μ K
  apply chart_integral_limit P R (fun n i => norm n ∘ Z i) mobs obs mo N mN A.shape A.mono A.continuous lu g cg (I+1) _ _ _ f
  · let E := fun n => (norm n) ⁻¹' W
    have rate := domain_marked_rectangle ν μ G mG conditional A r q hq K H bounded r1 l u lu.le univ MeasurableSet.univ
    change Tendsto (fun n : ℕ => (n:ℝ)*ν.real (E n)) atTop (𝓝 I) at rate
    filter_upwards [rate.eventually_le_const (show I < I+1 by linarith)] with n small
    have mn : Measurable (norm n) := ((measurable_fst.sub_const _).div_const _).prodMk measurable_snd
    have marg' (i) : P.real ((norm n ∘ Z i) ⁻¹' W) = ν.real (E n) := congrArg ENNReal.toReal
      ((marg i).measure_preimage ((mn (measurableSet_Ioc.prod MeasurableSet.univ)).nullMeasurableSet))
    exact (mean_fixed_windowCount P (mobs n) (measurableSet_Ioc.prod MeasurableSet.univ) marg' n).trans_le small
  · have h := (band_count_moments R μ Y mY indY law K mK pK T posT b (fun x _ => cap x)).1
    apply h.congr
    filter_upwards [marked_arrival_paths R μ Y mY indY law] with w hw
    apply congrArg Nat.cast
    unfold stoppedCount stoppedArrivalSum windowCount
    apply Finset.sum_congr rfl
    intro i _
    have hp : 0 < time i w := by
      dsimp [time,markedArrivalTime]
      rw [Finset.sum_range_succ]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hw.1 j).le) (hw.1 i)
    have hh : (time i w,(Y i w).2) ∈ arrivalBand b K ↔ obs i w ∈ W := by
      rw [in_arrivalBand b K pK A.shape A.mono _ hp,reg A.shape]
    change (arrivalBand b K).indicator (fun _ => (1:ℕ)) (time i w,(Y i w).2) = W.indicator (fun _ => 1) (obs i w)
    simp only [Set.indicator_apply,hh]
  · intro n k cells v dis within test
    have ss := regression_step_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1
      cells dis mK pK R Y mY indY law (fun m a ok => sampling m a
        (fun i => by obtain ⟨j,d,w,e⟩ := ok i; rw [e]; exact ((cells j).leaf_bounds d w).1.trans (within j)))
      v test ‖test‖ (fun x => test.norm_coe_le_norm x)
    have eq := stopEq (bandStep cells A.shape v) (fun z hz => Finset.sum_eq_zero fun j _ =>
      indicator_of_not_mem (fun h => (not_le_of_gt hz) (h.1.1.trans (A.mono.monotone (within j)))) _)
    exact (integral_congr_ae (eq.mono fun _ hh => congrArg test hh)).symm ▸ ss

theorem regression_chart_integrals {Ω Ω' D V : Type*} [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    ∀ (l u : ℝ), l < u → ∀ g : ℝ × D → V, Continuous g →
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, (a i).hi ≤ u) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), MeyerConditions P
          (fun n i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))))) →
    let W := Ioc (A.shape l) (A.shape u) ×ˢ (univ : Set D)
    ∀ f : V →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i)
      (W.indicator g) (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, W.indicator g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro cut norm l u lu g cg sampling
  apply regression_chart_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK R Y mY indY law l u lu g cg 
  intro m a ok dis S
  exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
    (fun _ _ _ _ ne => dis ne) (sampling.imp_right fun hs => ⟨hs.1,hs.2 m a ok dis S⟩)

end
end ExtremalQR.PointProcess
