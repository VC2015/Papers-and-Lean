import ExtremalQR.MixingMean
import ExtremalQR.HingeRectangleGrid

/-! The compact-design mean appearing in the linear term of (9.28).
Approximation by finitely many design cells allows arbitrary mark atoms. -/
open Filter Set MeasureTheory ProbabilityTheory Metric
open scoped Topology Classical
namespace ExtremalQR.PointProcess
noncomputable section

theorem mixing_hit_mean_abs {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → E) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (α : ℕ → ℝ) (decay : Tendsto α atTop (𝓝 0))
    (mix : ∀ k g U, MeasurableSet[observationField Z (Iic k)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (k+g))] V →
        |P.real (U ∩ V)-P.real U*P.real V| ≤ α g)
    (B : Set E) (mB : MeasurableSet B) :
    Tendsto (fun n => ∫ w, |hitAverage (fun i => Z i ⁻¹' B) n w - ν.real B| ∂P) atTop (𝓝 0) := by
  let err := fun n w => hitAverage (fun i => Z i ⁻¹' B) n w - ν.real B
  have m (n) : Measurable (err n) := ((Finset.measurable_sum _ fun i _ =>
    measurable_const.indicator ((marg i).measurable mB)).div_const _).sub_const _
  have sqi (n) : Integrable (fun w => (err n w)^2) P := by
    have h (w) : |hitAverage (fun i => Z i ⁻¹' B) n w| ≤ (n:ℝ)/n := by
      simp only [hitAverage,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
          by_cases h : Z i w ∈ B <;> simp [h]
        _ = _ := by simp
    have bd (w) : |err n w| ≤ (n:ℝ)/n + |ν.real B| := (abs_sub _ _).trans (add_le_add_right (h w) _)
    exact (integrable_const (((n:ℝ)/n + |ν.real B|)^2)).mono' ((m n).pow_const 2).aestronglyMeasurable
      (.of_forall fun w => by
        change |(err n w)^2| ≤ _
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.mp (bd w)).1 (abs_le.mp (bd w)).2)
  have lim := mixing_hit_mean_square P ν Z marg α decay mix B mB
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε/2
  have ht : 0 < t := half_pos he
  filter_upwards [lim.eventually_lt_const (mul_pos ht ht)] with n hn
  change (∫ w, (err n w)^2 ∂P) < t*t at hn
  change dist (∫ w, |err n w| ∂P) 0 < ε
  have bound : (∫ w, |err n w| ∂P) ≤ ∫ w, t+(err n w)^2/t ∂P := by
    apply integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _) ((integrable_const t).add ((sqi n).div_const _))
    apply ae_of_all
    intro w
    by_cases h : |err n w| ≤ t
    · exact h.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) ht.le))
    · have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (abs_nonneg (err n w))
      rw [← sq, sq_abs] at h'
      exact (le_div_iff₀ ht).mpr h' |>.trans (le_add_of_nonneg_left ht.le)
  rw [integral_add (integrable_const t) ((sqi n).div_const _),integral_const,integral_div] at bound
  simp only [measureReal_univ_eq_one,one_smul] at bound
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have := (div_lt_iff₀ ht).mpr hn
  dsimp [t] at *
  linarith

theorem continuous_design_mean {Ω D : Type*} [MeasurableSpace Ω] [MetricSpace D] [CompactSpace D]
    [MeasurableSpace D] [BorelSpace D] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν] (Z : ℕ → Ω → ℝ × D)
    (marg : ∀ i, MeasurePreserving (Z i) P ν) (f : D → ℝ) (cf : Continuous f)
    (hits : ∀ B : Set D, MeasurableSet B → Tendsto (fun n => ∫ w,
      |hitAverage (fun i => Z i ⁻¹' (univ ×ˢ B)) n w-ν.real (univ ×ˢ B)| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |(∑ i ∈ Finset.range n, f (Z i w).2)/(n:ℝ) -
      ∫ z, f z.2 ∂ν| ∂P) atTop (𝓝 0) := by
  classical
  obtain ⟨H,bound⟩ := (isCompact_range cf.abs).bddAbove
  have fi : Integrable (fun z : ℝ × D => f z.2) ν := (integrable_const H).mono'
    (cf.measurable.comp measurable_snd).aestronglyMeasurable (.of_forall fun z => bound (mem_range_self z.2))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε/4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨r,hr,near⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cf) t ht
  obtain ⟨k,c,B,mb,dis,cover,diam⟩ := mark_partition (D := D) hr
  let A := fun j => (univ : Set ℝ) ×ˢ B j
  let g := fun z : ℝ × D => ∑ j, (A j).indicator (fun _ => f (c j)) z
  have mg (j) : MeasurableSet (A j) := MeasurableSet.univ.prod (mb j)
  have acc (z : ℝ × D) : |f z.2-g z| ≤ t := by
    obtain ⟨i,hit⟩ := cover z.2
    have mem : z ∈ A i := ⟨trivial,hit⟩
    dsimp only [g]
    rw [Finset.sum_eq_single i,indicator_of_mem mem]
    · exact (near (diam i _ hit)).le
    · intro j _ ne; exact indicator_of_not_mem (fun h => Set.disjoint_left.mp (dis ne) h.2 hit) _
    · simp
  have gi : Integrable g ν := integrable_finset_sum _ fun j _ => (integrable_const _).indicator (mg j)
  have bias : |(∫ z, f z.2 ∂ν)-(∫ z, g z ∂ν)| ≤ t := by
    rw [← integral_sub fi gi,← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (fi.sub gi).norm (integrable_const t) acc).trans_eq (by simp))
  let e := fun n j w => hitAverage (fun i => Z i ⁻¹' A j) n w - ν.real (A j)
  have me (n j) : Measurable (e n j) := ((Finset.measurable_sum _ fun i _ =>
    measurable_const.indicator ((marg i).measurable (mg j))).div_const _).sub_const _
  have ie (n j) : Integrable (fun w => |e n j w|) P := by
    apply Integrable.abs
    apply Integrable.sub _ (integrable_const _)
    exact (integrable_finset_sum _ fun i _ => (integrable_const (1:ℝ)).indicator
      ((marg i).measurable (mg j))).div_const _
  have lim : Tendsto (fun n => ∑ j, |f (c j)| * (∫ w, |e n j w| ∂P)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => (hits (B j) (mb j)).const_mul |f (c j)|)
  filter_upwards [lim.eventually_lt_const ht,eventually_gt_atTop (0:ℕ)] with n hn np
  have pn : 0 < (n:ℝ) := by exact_mod_cast np
  have gs (w) : (∑ i ∈ Finset.range n, g (Z i w))/(n:ℝ) - (∫ z, g z ∂ν) = ∑ j, f (c j)*e n j w := by
    dsimp only [g,e,hitAverage]
    rw [Finset.sum_comm,Finset.sum_div,integral_finset_sum _ (fun j _ => (integrable_const _).indicator (mg j)),← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (mg j),smul_eq_mul,mul_sub,← mul_div_assoc,Finset.mul_sum,mul_comm (ν.real _)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : Z i w ∈ A j <;> simp [h]
  have point (w) :
      |(∑ i ∈ Finset.range n, f (Z i w).2)/(n:ℝ) - ∫ z, f z.2 ∂ν| ≤
        (t+t)+∑ j, |f (c j)| * |e n j w| := by
    have da : |(∑ i ∈ Finset.range n, f (Z i w).2)/(n:ℝ)-(∑ i ∈ Finset.range n, g (Z i w))/(n:ℝ)| ≤ t := by
      rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_nonneg pn.le]
      apply (div_le_iff₀ pn).mpr
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => acc (Z i w))).trans_eq (by simp [mul_comm]))
    have dg := Finset.abs_sum_le_sum_abs (fun j => f (c j)*e n j w) Finset.univ
    rw [← gs] at dg
    simp only [abs_mul] at dg
    have tri := dist_triangle4 ((∑ i ∈ Finset.range n, f (Z i w).2)/(n:ℝ))
      ((∑ i ∈ Finset.range n, g (Z i w))/(n:ℝ)) (∫ z, g z ∂ν) (∫ z, f z.2 ∂ν)
    rw [dist_comm (∫ z, g z ∂ν)] at tri
    simp only [Real.dist_eq] at tri
    linarith only [tri,da,bias,dg]
  have integ := fun j => (ie n j).const_mul |f (c j)|
  have est := integral_mono_of_nonneg (μ := P) (.of_forall fun w => abs_nonneg _) ((integrable_const (t+t)).add
    (integrable_finset_sum _ fun j _ => integ j)) (.of_forall point)
  simp only [Pi.add_apply] at est
  rw [integral_add (integrable_const (t+t)) (integrable_finset_sum _ fun j _ => integ j)] at est
  simp only [integral_const,measureReal_univ_eq_one,one_smul,integral_finset_sum _ (fun j _ => integ j),
    integral_const_mul] at est
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  dsimp [t] at *
  linarith only [est,hn,he]
end
end ExtremalQR.PointProcess
