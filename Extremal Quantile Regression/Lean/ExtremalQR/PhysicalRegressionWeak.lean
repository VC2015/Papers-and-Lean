import ExtremalQR.PhysicalArrivalLaw
import ExtremalQR.RareRowChange
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

theorem physical_regression_weak {Ω Ω' D : Type*} [MetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
    (P : ProbabilityMeasure Ω) (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P.toMeasure ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (C : PaperPointAxis A.shape) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : ProbabilityMeasure Ω') (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R.toMeasure) (law : ∀ i, R.toMeasure.map (Y i) = (expMeasure 1).prod μ) :
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    (iIndepFun Z P.toMeasure ∨ StationarySampling P.toMeasure ν Z A.shape norm) →
    Extreme.WeakLimit P R (fun n w => transportPoints (C.physicalMap A.mono) (C.row n (fun i => norm n (Z i w))))
      (fun w => physicalArrivals C A.mono K pK H (fun x => (le_abs_self _).trans (bounded x)) (fun j => Y j w)) := by
  classical
  intro norm sample
  letI : Nonempty D := Measure.nonempty_of_neZero μ
  have lim := regression_point_weak P ν Z marg μ G mG conditional A C.toResponsePointChart r q hq K H bounded
    r1 mK pK R Y mY indY law sample
  let bad := fun n => {w | ∃ i < n, ((norm n (Z i w)).1:EReal) < C.lo}
  have rare : Tendsto (fun n => P.toMeasure.real (bad n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    obtain ⟨l,hl⟩ := (sample_lower_chart_negligible P.toMeasure ν Z marg μ G mG conditional A r q hq K H bounded r1 ε pos).exists
    filter_upwards [hl] with n hn
    have sub : bad n ⊆ {w | ∃ i < n, (norm n (Z i w)).1 ≤ A.shape l} := by
      rintro w ⟨i,hi,lo⟩
      exact ⟨i,hi,by exact_mod_cast (lo.trans (C.interior_at l).1).le⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono sub).trans_lt hn
  have mn n : Measurable (norm n) := ((measurable_fst.sub_const _).div_const _).prodMk measurable_snd
  have mrow n := C.row_measurable n (fun i => norm n ∘ Z i) (fun i => (mn n).comp (marg i).measurable)
  have limited := weak_limit_off_rare_rows P R lim mrow bad rare (fun n w good =>
    C.row_agrees n _ (fun i hi => le_of_not_gt (fun small => good ⟨i,hi,small⟩)))
  exact transport_weak_points P R limited (C.physicalMap A.mono)
end
end ExtremalQR.PointProcess
