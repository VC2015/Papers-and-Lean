import ExtremalQR.EmpiricalPointMeasure
import ExtremalQR.RegressionQuantileLimit
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Topology ENNReal NNReal CompactlySupported BoundedContinuousFunction
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

/-- The full vague weak law of the empirical process under either sampling
clause, with all three response spaces expressed in the coordinate h. -/
theorem regression_point_weak {Ω Ω' D : Type*} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : ProbabilityMeasure Ω) (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P.toMeasure ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (C : ResponsePointChart A.shape) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : ProbabilityMeasure Ω') (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R.toMeasure) (law : ∀ i, R.toMeasure.map (Y i) = (expMeasure 1).prod μ) :
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P.toMeasure ∨ StationarySampling P.toMeasure ν Z A.shape norm) →
    Extreme.WeakLimit P R (fun n w => empiricalPointMeasure C n (fun i => norm n (Z i w)))
      (fun w => arrivalPointMeasure K pK H (fun x => (le_abs_self _).trans (bounded x)) (fun j => Y j w)) := by
  classical
  intro norm sample
  letI : Nonempty D := Measure.nonempty_of_neZero μ
  let bound := fun x => (le_abs_self _).trans (bounded x)
  let X := fun n w => empiricalPointMeasure C n (fun i => norm n (Z i w))
  let M := fun w => arrivalPointMeasure K pK H bound (fun j => Y j w)
  have mn n : Measurable (norm n) := ((measurable_fst.sub_const _).div_const _).prodMk measurable_snd
  have mx n : Measurable (X n) := empiricalPointMeasure_measurable C n _ (fun i => (mn n).comp (marg i).measurable)
  have my : Measurable M := measurable_arrivalPointMeasure K mK pK H bound Y mY
  refine ⟨fun n => (mx n).aemeasurable,my.aemeasurable,?_⟩
  letI := vague_lindelof (E := ℝ≥0 × D)
  apply VaguePointMeasure.weak_of_integral_vectors
  intro s
  let f := fun j : s => j.1
  let g := fun (z : ℝ × D) (i : s) => if C.h z.1 = ∞ then 0 else f i ((C.h z.1).toNNReal,z.2)
  obtain ⟨u,cg,off⟩ := continuous_chart_tests C f
  change Continuous g at cg
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro test
  have lawG := regression_upper_integrals_of_void P.toMeasure ν Z marg μ G mG conditional A r q hq K H bounded r1
    mK pK R.toMeasure Y mY indY law u g cg off (fun m a _ dis S => by
      rcases sample with ind|stationary
      · exact regression_union_void P.toMeasure ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
          (fun _ _ _ _ ne => dis ne) (.inl ind)
      · exact stationary_regression_band_void P.toMeasure ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK S a
          (fun _ _ _ _ ne => dis ne) stationary) test
  let obs := observe VaguePointMeasure.eval s
  have mo : Measurable obs := VaguePointMeasure.measurable_tests s
  have read (p : ProbabilityMeasure (VaguePointMeasure (ℝ≥0 × D))) :
      (∫ v, test v ∂(p.map mo.aemeasurable)) = ∫ v, test (obs v) ∂ p :=
    integral_map mo.aemeasurable test.continuous.aestronglyMeasurable
  have mf := test.continuous.measurable.comp mo
  have a (n) : (∫ v, test v ∂((P.map (mx n).aemeasurable).map mo.aemeasurable)) =
      ∫ w, test (windowSum (fun i => norm n ∘ Z i) g (w,n)) ∂ P := by
    refine ((read (P.map (mx n).aemeasurable)).trans (integral_map (μ := P.toMeasure) (mx n).aemeasurable mf.aestronglyMeasurable)).trans ?_
    apply integral_congr_ae
    apply ae_of_all
    intro w
    apply congrArg test
    funext j
    simpa only [windowSum,Finset.sum_apply,Function.comp_apply] using empiricalPointMeasure_eval C n
      (fun i => norm n (Z i w)) (f j)
  have b : (∫ v, test v ∂((R.map my.aemeasurable).map mo.aemeasurable)) =
      ∫ w, test (∑' i, g (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R := by
    refine ((read (R.map my.aemeasurable)).trans (integral_map (μ := R.toMeasure) my.aemeasurable mf.aestronglyMeasurable)).trans ?_
    apply integral_congr_ae
    filter_upwards [marked_arrival_paths R.toMeasure μ Y mY indY law] with w path
    apply congrArg test
    apply (arrivalPointMeasure_eval_vector K pK H bound _ path.2 f).trans
    apply tsum_congr
    intro i
    have pos : 0 < markedArrivalTime (fun j => Y j w) (i+1) := by
      rw [markedArrivalTime,Finset.sum_range_succ]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (path.1 j).le) (path.1 i)
    funext j
    simp [g,C.inverse_chart,Real.exp_log (div_pos pos (pK _)),arrivalLocation,ENNReal.ofReal]
  simp only [a,b]
  exact lawG
end
end ExtremalQR.PointProcess
