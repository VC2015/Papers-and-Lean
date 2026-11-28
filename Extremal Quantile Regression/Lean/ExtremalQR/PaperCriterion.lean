import ExtremalQR.PaperHingeLimit
import ExtremalQR.CriterionDrift

/-! Joint finite-dimensional convergence of the interior objective (9.28).
Each coordinate may use its own rank sequence and design predictor. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical BoundedContinuousFunction
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

theorem paper_joint_criterion_data {Ω Ω' D : Type*} {d : ℕ} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P ∨ StationarySampling P ν Z A.shape norm) →
    ∀ (δ : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) →
    (A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      (∃ ξ > (0:ℝ), A.shape = (fun s => -Real.exp (-ξ*s)) ∧ 0 < δ ∧ ∀ i x, v i x < 0)) →
    ∀ (τ : Fin d → ℕ → ℝ) (k : Fin d → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    let g := fun (z : ℝ × D) (j : Fin d) => cutHinge δ z.1 (v j z.2)
    let Y' := fun w => ∑' i, g (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)
    (∀ n, Measurable (fun w => (windowSum (fun i => norm n ∘ Z i) g (w,n)) -
      (fun j => τ j n * ∑ i ∈ Finset.range n, v j (Z i w).2))) ∧
    AEMeasurable (fun w => Y' w-(fun j => k j * ∫ z, v j z.2 ∂ν)) R ∧
    (∀ᵐ w ∂ R, ∀ᶠ i in atTop,
      let J := A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2));
      -δ ≤ J ∧ ∀ j, v j (Y i w).2 ≤ J) ∧
    ∀ f : (Fin d → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ w,
      f ((windowSum (fun i => norm n ∘ Z i) g (w,n)) -
        (fun j => τ j n * ∑ i ∈ Finset.range n, v j (Z i w).2)) ∂P) atTop
      (𝓝 (∫ w, f (Y' w-(fun j => k j * ∫ z, v j z.2 ∂ν)) ∂ R)) := by
  classical
  intro norm sample δ v cv domain τ k rank g Y'
  obtain ⟨u,hd,upper⟩ := hinge_chart_upper v cv δ A.shape domain
  have cg : Continuous g := continuous_pi fun i =>
    (cutHinge_continuous δ).comp (continuous_fst.prodMk ((cv i).comp continuous_snd))
  have off (z : ℝ × D) (hz : A.shape u < z.1) : g z = 0 :=
    funext fun i => cutHinge_right δ _ _ ((upper i z.2).trans hz.le) (hd.trans hz.le)
  let X := fun n w => windowSum (fun i => norm n ∘ Z i) g (w,n)
  have hinges : ∀ f : (Fin d → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (X n w) ∂P) atTop (𝓝 (∫ w, f (Y' w) ∂ R)) := by
    apply regression_upper_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK
      R Y mY indY law u g cg off
    intro m a _ dis S
    rcases sample with ind | stationary
    · exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
        (fun _ _ _ _ ne => dis ne) (.inl ind)
    · exact stationary_regression_band_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK S a
        (fun _ _ _ _ ne => dis ne) stationary
  have mnorm (n) : Measurable (norm n) := ((measurable_fst.sub_const _).div_const _).prodMk measurable_snd
  have mX (n) : Measurable (X n) := by
    exact Finset.measurable_sum (Finset.range n) fun i _ =>
      cg.measurable.comp ((mnorm n).comp (marg i).measurable)
  let time := fun i w => markedArrivalTime (fun j => Y j w) (i+1)
  let obs := fun i w => (A.shape (Real.log (time i w/K (Y i w).2)),(Y i w).2)
  have mt (i) : Measurable (time i) := Finset.measurable_sum _ fun j _ => (mY j).fst
  have mo (i) : Measurable (obs i) := (A.continuous.measurable.comp
    ((mt i).div (mK.comp (mY i).snd)).log).prodMk (mY i).snd
  have escape : ∀ᵐ w ∂ R, ∀ᶠ i in atTop, A.shape u < (obs i w).1 := by
    filter_upwards [marked_arrival_paths R μ Y mY indY law] with w hw
    let T := (max H 0+1)*Real.exp u
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.2.eventually_gt_atTop T)
    filter_upwards [eventually_ge_atTop N] with i hi
    have ht : T < time i w := hN i hi
    have cap : K (Y i w).2*Real.exp u ≤ T := mul_le_mul_of_nonneg_right
      (by linarith [((le_abs_self _).trans (bounded (Y i w).2)).trans (le_max_left H 0)]) (Real.exp_pos _).le
    have hT : 0 < T := by dsimp [T]; positivity
    apply A.mono
    apply (Real.lt_log_iff_exp_lt (div_pos (hT.trans ht) (pK _))).mpr
    exact (lt_div_iff₀ (pK _)).mpr (by simpa only [mul_comm] using cap.trans_lt ht)
  have my : AEMeasurable Y' R := by
    apply AEStronglyMeasurable.aemeasurable
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n => (Finset.measurable_sum (Finset.range n) fun i _ => cg.measurable.comp (mo i)).aestronglyMeasurable)
    filter_upwards [escape] with w hw
    obtain ⟨N,hN⟩ := eventually_atTop.mp hw
    apply HasSum.tendsto_sum_nat
    apply Summable.hasSum
    apply summable_of_finite_support
    apply (finite_Iio N).subset
    intro i hi
    exact lt_of_not_ge fun h => hi (off _ (hN i h))
  let Dn := fun n w j => τ j n * ∑ i ∈ Finset.range n, v j (Z i w).2
  let c := fun j => k j * ∫ z, v j z.2 ∂ν
  have mv (j i) := (cv j).measurable.comp (marg i).measurable.snd
  have md (n) : Measurable (Dn n) := measurable_pi_lambda _ fun j =>
    (Finset.measurable_sum _ fun i _ => mv j i).const_mul _
  refine ⟨fun n => (mX n).sub (md n), my.sub aemeasurable_const, ?_, ?_⟩
  · filter_upwards [escape] with w hw
    filter_upwards [hw] with i hi
    exact ⟨hd.trans hi.le,fun j => (upper j _).trans hi.le⟩
  apply weak_subtract_design P R X mX Y' my hinges Dn md c
  · intro n j
    obtain ⟨M,bd⟩ := (isCompact_range (cv j).abs).bddAbove
    have iv (i) : Integrable (fun w => v j (Z i w).2) P := (integrable_const M).mono'
      (mv j i).aestronglyMeasurable (.of_forall fun w => bd (mem_range_self _))
    exact (((integrable_finset_sum _ fun i _ => iv i).const_mul _).sub (integrable_const _)).abs
  · exact fun j => paper_design_drift P ν Z marg A.shape norm sample (v j) (cv j) (τ j) (k j) (rank j)

theorem paper_joint_criterion {Ω Ω' D : Type*} {d : ℕ} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P ∨ StationarySampling P ν Z A.shape norm) →
    ∀ (δ : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) →
    (A.shape = id ∨ (∃ ξ < (0:ℝ), A.shape = fun s => Real.exp (-ξ*s)) ∨
      (∃ ξ > (0:ℝ), A.shape = (fun s => -Real.exp (-ξ*s)) ∧ 0 < δ ∧ ∀ i x, v i x < 0)) →
    ∀ (τ : Fin d → ℕ → ℝ) (k : Fin d → ℝ), (∀ j, Tendsto (fun n : ℕ => (n:ℝ)*τ j n) atTop (𝓝 (k j))) →
    let g := fun (z : ℝ × D) (j : Fin d) => cutHinge δ z.1 (v j z.2)
    let Y' := fun w => ∑' i, g (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)
    ∀ f : (Fin d → ℝ) →ᵇ ℝ, Tendsto (fun n => ∫ w,
      f ((windowSum (fun i => norm n ∘ Z i) g (w,n)) -
        (fun j => τ j n * ∑ i ∈ Finset.range n, v j (Z i w).2)) ∂P) atTop
      (𝓝 (∫ w, f (Y' w-(fun j => k j * ∫ z, v j z.2 ∂ν)) ∂ R)) := by
  intro norm sample δ v cv domain τ k rank
  exact (paper_joint_criterion_data P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK
    R Y mY indY law sample δ v cv domain τ k rank).2.2.2
end
end ExtremalQR.Extreme
