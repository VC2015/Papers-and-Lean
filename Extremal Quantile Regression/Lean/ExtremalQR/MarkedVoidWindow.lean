import ExtremalQR.UniformMarkedWindow

/-! To compare void probabilities we also need discontinuous location
weights. A bounded pointwise approximation in the time variable suffices.
In particular the mark distribution may put mass on a mark face. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace ExtremalQR.PointProcess
noncomputable section

structure TimeWeightLimit {D : Type*} [MeasurableSpace D] (f : ℝ → D → ℝ) where
  approx : ℕ → ℝ → D → ℝ
  measurable : ∀ m, Measurable (Function.uncurry (approx m))
  time_continuous : ∀ m d, Continuous (fun t => approx m t d)
  bounded : ∀ m t d, approx m t d ∈ Icc 0 1
  limit : ∀ t d, Tendsto (fun m => approx m t d) atTop (𝓝 (f t d))

private theorem weight_limit {D : Type*} (q : ℕ → ℝ → D → ℝ) (f : ℝ → D → ℝ)
    (lim : ∀ s x, Tendsto (fun m => q m s x) atTop (𝓝 (f s x))) (T : ℝ) (n : ℕ)
    (a : ℝ) (z : Fin (n+1) → ℝ × D) :
    Tendsto (fun m => arrivalWeight (q m) T n a z) atTop (𝓝 (arrivalWeight f T n a z)) := by
  induction n generalizing a with
  | zero =>
    exact tendsto_const_nhds
  | succ n ih =>
    by_cases h : a+(z 0).1 ≤ T
    · simp only [arrivalWeight,if_pos h]
      exact (lim _ _).mul (ih _ _)
    · simp only [arrivalWeight,if_neg h]
      exact tendsto_const_nhds

/-- Equality of the two constructions extends to [0,1]-valued pointwise
limits of admissible weights. No regularity of the marks is required. -/
theorem match_window_weight_limit {D : Type*} [MeasurableSpace D] (ν : Measure D)
    [IsProbabilityMeasure ν] (q : ℝ → D → ℝ) (G : TimeWeightLimit q)
    (n : ℕ) (a T : ℝ) (ha : a < T) :
    (∫ z, arrivalWeight q T n a z ∂Measure.pi (fun _ => (expMeasure 1).prod ν)) =
      poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n *
      (∫ z : Fin n → ℝ × D, ∏ i, q (z i).1 (z i).2 ∂Measure.pi (fun _ => windowLocation ν a T)) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  have bp (m t d) : |G.approx m t d| ≤ 1 := by
    rw [abs_of_nonneg (G.bounded m t d).1]; exact (G.bounded m t d).2
  have probT : IsProbabilityMeasure (cond volume (Ioc a T)) :=
    cond_isProbabilityMeasure_of_finite (by rw [Real.volume_Ioc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)).ne')
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  letI : IsProbabilityMeasure (windowLocation ν a T) := by unfold windowLocation; infer_instance
  let L := fun m => ∫ z, arrivalWeight (G.approx m) T n a z ∂Measure.pi (fun _ => (expMeasure 1).prod ν)
  let R := fun m => ∫ z : Fin n → ℝ × D, ∏ i, G.approx m (z i).1 (z i).2
    ∂Measure.pi (fun _ => windowLocation ν a T)
  have left : Tendsto L atTop (𝓝 (∫ z, arrivalWeight q T n a z ∂Measure.pi (fun _ => (expMeasure 1).prod ν))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun m => ((measurable_arrivalWeight (G.measurable m) T n).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun m => .of_forall (arrivalWeight_bound (G.approx m) T (bp m) n a)
    · exact .of_forall (weight_limit G.approx q G.limit T n a)
  have right : Tendsto R atTop (𝓝 (∫ z : Fin n → ℝ × D, ∏ i, q (z i).1 (z i).2
      ∂Measure.pi (fun _ => windowLocation ν a T))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun m => (Finset.measurable_prod _ (fun i _ => (G.measurable m).comp (measurable_pi_apply i))).aestronglyMeasurable
    · exact integrable_const _
    · intro m
      apply Filter.Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => bp _ _ _)
    · exact .of_forall fun z => tendsto_finset_prod _ fun i _ => G.limit _ _
  apply tendsto_nhds_unique left
  apply (right.const_mul (poissonPMFReal ⟨T-a,sub_nonneg.mpr ha.le⟩ n)).congr
  intro m
  exact (arrivals_match_uniform_window ν (G.approx m) (G.measurable m) (G.time_continuous m) (bp m) n a T ha).symm

private def upperRamp (m : ℕ) (t c : ℝ) : ℝ :=
  max 0 (min 1 (1-(m:ℝ)*max (t-c) 0))

private theorem ramp_bounds (m : ℕ) (t c : ℝ) : upperRamp m t c ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem ramp_limit (t c : ℝ) : Tendsto (fun m => upperRamp m t c) atTop
    (𝓝 (if t ≤ c then (1:ℝ) else 0)) := by
  by_cases h : t ≤ c
  · have eq (m) : upperRamp m t c = 1 := by simp [upperRamp,max_eq_right (sub_nonpos.mpr h)]
    simp [eq,h]
  · rw [if_neg h]
    have pos : 0 < t-c := sub_pos.mpr (lt_of_not_ge h)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/(t-c))] with m hm
    have big := (div_le_iff₀ pos).mp hm
    simp [upperRamp,max_eq_left pos.le, max_eq_left (show min 1 (1-(m:ℝ)*(t-c)) ≤ 0 from
      (min_le_right _ _).trans (by linarith))]

/-- Half-open time slabs with measurable, mark-dependent endpoints admit
bounded continuous-in-time weights converging at every point, including both
faces. Mark restrictions may be arbitrary measurable sets. -/
def slab_weight_limit {D : Type*} [MeasurableSpace D] (lo hi : D → ℝ)
    (ml : Measurable lo) (mh : Measurable hi) (B : Set D) (mb : MeasurableSet B) :
    TimeWeightLimit (fun t x => if x ∈ B ∧ t ∈ Ioc (lo x) (hi x) then (1:ℝ) else 0) := by
  classical
  let u := fun m (t : ℝ) x => if x ∈ B then (1-upperRamp m t (lo x))*upperRamp m t (hi x) else 0
  refine ⟨u,?_,?_,?_,?_⟩
  · intro m
    change Measurable (fun z : ℝ × D => if z.2 ∈ B then
      (1-upperRamp m z.1 (lo z.2))*upperRamp m z.1 (hi z.2) else 0)
    apply Measurable.ite (mb.preimage measurable_snd) _ measurable_const
    unfold upperRamp
    fun_prop
  · intro m x
    by_cases h : x ∈ B <;> simp only [u, h, if_true,if_false]
    · unfold upperRamp; fun_prop
    · exact continuous_const
  · intro m t x
    by_cases h : x ∈ B
    · simp only [u,if_pos h]
      obtain ⟨hl,hu⟩ := ramp_bounds m t (lo x)
      obtain ⟨hl',hu'⟩ := ramp_bounds m t (hi x)
      exact ⟨mul_nonneg (sub_nonneg.mpr hu) hl',mul_le_one₀ (by linarith) hl' hu'⟩
    · simp [u,h]
  · intro t x
    by_cases h : x ∈ B
    · have e := (tendsto_const_nhds (x := (1:ℝ))).sub (ramp_limit t (lo x))
      have v := e.mul (ramp_limit t (hi x))
      by_cases l : t ≤ lo x <;> by_cases u' : t ≤ hi x <;>
        simpa [u,h,Set.mem_Ioc,l,u',show lo x < t ↔ ¬ t ≤ lo x from lt_iff_not_ge _ _] using v
    · simp [u,h]

def TimeWeightLimit.complement {D : Type*} [MeasurableSpace D] {f : ℝ → D → ℝ}
    (G : TimeWeightLimit f) : TimeWeightLimit (fun t x => 1-f t x) where
  approx m t x := 1-G.approx m t x
  measurable m := measurable_const.sub (G.measurable m)
  time_continuous m d := continuous_const.sub (G.time_continuous m d)
  bounded m t x := ⟨sub_nonneg.mpr (G.bounded m t x).2,sub_le_self _ (G.bounded m t x).1⟩
  limit t x := tendsto_const_nhds.sub (G.limit t x)

def TimeWeightLimit.multiply {D : Type*} [MeasurableSpace D] {f g : ℝ → D → ℝ}
    (F : TimeWeightLimit f) (G : TimeWeightLimit g) : TimeWeightLimit (fun t x => f t x*g t x) where
  approx m t x := F.approx m t x * G.approx m t x
  measurable m := (F.measurable m).mul (G.measurable m)
  time_continuous m d := (F.time_continuous m d).mul (G.time_continuous m d)
  bounded m t x := ⟨mul_nonneg (F.bounded m t x).1 (G.bounded m t x).1,
    mul_le_one₀ (F.bounded m t x).2 (G.bounded m t x).1 (G.bounded m t x).2⟩
  limit t x := (F.limit t x).mul (G.limit t x)

end
end ExtremalQR.PointProcess
