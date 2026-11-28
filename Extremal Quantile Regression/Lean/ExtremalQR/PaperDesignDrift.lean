import ExtremalQR.PaperSampling
import ExtremalQR.DesignMeanLaw

/-! The linear term of the criterion uses all design observations.
The rare-event mixing coefficients alone do not control this term. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem iid_observation_mixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → E) (mZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z P) :
    ∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ ∀ k g U, MeasurableSet[observationField Z (Iic k)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (k+g))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α g := by
  let α := fun g : ℕ => if g = 0 then (1:ℝ) else 0
  refine ⟨α,tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun g hg => (if_neg hg.ne').symm),?_⟩
  intro k g U hu V hv
  by_cases e : g = 0
  · have le (S : Set Ω) : P.real S ≤ 1 := (measureReal_mono (μ := P) (subset_univ S)).trans_eq measureReal_univ_eq_one
    dsimp [α]
    rw [if_pos e,abs_le]
    have hi := mul_le_mul (le U) (le V) measureReal_nonneg zero_le_one
    constructor <;> nlinarith [le (U ∩ V),measureReal_nonneg (μ := P) (s := U ∩ V),
      mul_nonneg (measureReal_nonneg (μ := P) (s := U)) (measureReal_nonneg (μ := P) (s := V))]
  · have sep : Disjoint (Iic k) (Ici (k+g)) := Set.disjoint_left.mpr fun i hi hj => by
      change i ≤ k at hi
      change k+g ≤ i at hj
      omega
    have indep := indep_iSup_of_disjoint (fun i => (mZ i).comap_le) ((iIndepFun_iff_iIndep _ Z P).mp ind) sep
    have h : Indep (observationField Z (Iic k)) (observationField Z (Ici (k+g))) P := by
      simpa only [observationField,iSup_subtype] using indep
    have prod := (h.indepSet_of_measurableSet hu hv).measure_inter_eq_mul
    simp [α,e,Measure.real,prod,ENNReal.toReal_mul]

theorem paper_design_drift {Ω D : Type*} [MeasurableSpace Ω] [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν] (Z : ℕ → Ω → ℝ × D)
    (marg : ∀ i, MeasurePreserving (Z i) P ν) (h : ℝ → ℝ) (norm : ℕ → ℝ × D → ℝ × D)
    (sample : iIndepFun Z P ∨ StationarySampling P ν Z h norm)
    (v : D → ℝ) (cv : Continuous v) (τ : ℕ → ℝ) (k : ℝ)
    (rank : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 k)) :
    Tendsto (fun n => ∫ w, |τ n*(∑ i ∈ Finset.range n, v (Z i w).2) -
      k*(∫ z, v z.2 ∂ν)| ∂P) atTop (𝓝 0) := by
  obtain ⟨α,decay,mix⟩ := sample.elim (iid_observation_mixing P Z (fun i => (marg i).measurable)) (fun s => s.2.1)
  have law := continuous_design_mean P ν Z marg v cv (fun B mb =>
    mixing_hit_mean_abs P ν Z marg α decay mix _ (MeasurableSet.univ.prod mb))
  let p := ∫ z, v z.2 ∂ν
  let R := fun n : ℕ => (n:ℝ)*τ n
  let m := fun n w => (∑ i ∈ Finset.range n, v (Z i w).2)/(n:ℝ)
  obtain ⟨H,bd⟩ := (isCompact_range cv.abs).bddAbove
  have iv (i) : Integrable (fun w => v (Z i w).2) P := (integrable_const H).mono'
    (cv.measurable.comp (marg i).measurable.snd).aestronglyMeasurable (.of_forall fun w => bd (mem_range_self _))
  have im (n) : Integrable (m n) P := (integrable_finset_sum _ fun i _ => iv i).div_const _
  have err := (rank.abs.mul law).add ((rank.sub_const k).abs.mul_const |p|)
  simp only [mul_zero,sub_self,abs_zero,zero_mul,add_zero] at err
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds err (.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have bound (w) : |τ n*(∑ i ∈ Finset.range n, v (Z i w).2)-k*p| ≤ |R n| * |m n w-p| + |R n-k| * |p| := by
    rw [← abs_mul,← abs_mul]
    apply le_trans _ (abs_add_le _ _)
    apply le_of_eq
    congr 1
    dsimp [R,m]
    field_simp
    ring
  have est := integral_mono_of_nonneg (μ := P) (.of_forall fun _ => abs_nonneg _)
    ((((im n).sub (integrable_const p)).abs.const_mul |R n|).add (integrable_const (|R n-k| * |p|)))
    (.of_forall bound)
  simp only [Pi.add_apply] at est
  rw [integral_add (((im n).sub (integrable_const p)).abs.const_mul |R n|) (integrable_const _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] at est
  exact est
end
end ExtremalQR.PointProcess
