import ExtremalQR.CanonicalUnionVoid
import ExtremalQR.EmpiricalArrivalIntegrals

/-! The actual stopped exponential arrivals and the Poisson sample of
uniform locations have the same cell-count law. Indicator weights are
obtained by pointwise approximation in the time coordinate. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical BoundedContinuousFunction
namespace ExtremalQR.PointProcess
noncomputable section

private theorem integral_test_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (mX : ∀ n, Measurable (X n)) (lim : ∀ w, Tendsto (fun n => X n w) atTop (𝓝 (Y w)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, f (X n w) ∂P) atTop (𝓝 (∫ w, f (Y w) ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (mX n)).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun w => f.norm_coe_le_norm _) (.of_forall fun w => f.continuous.continuousAt.tendsto.comp (lim w))

theorem canonical_weight_limit_law {Ω Ω' D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (μ : Measure D) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z P) (law : ∀ i, P.map (Z i) = (expMeasure 1).prod μ)
    (T : ℝ) (hT : 0 < T) (Y : ℕ → Ω' → ℝ × D)
    (hY : ∀ i, MeasurePreserving (Y i) Q (windowLocation μ 0 T)) (indY : iIndepFun Y Q)
    (g : ℝ → D → ℝ) (mg : Measurable (Function.uncurry g)) (G : TimeWeightLimit g) :
    P.map (fun w => stoppedArrivalSum g T (fun i => Z i w)) =
      (Q.prod (poissonMeasure ⟨T,hT.le⟩)).map (windowSum Y (Function.uncurry g)) := by
  let X := fun (h : ℝ → D → ℝ) w => stoppedArrivalSum h T (fun i => Z i w)
  let U := fun (h : ℝ → D → ℝ) => windowSum Y (Function.uncurry h)
  let R := Q.prod (poissonMeasure ⟨T,hT.le⟩)
  have mx h (mh : Measurable (Function.uncurry h)) : Measurable (X h) := measurable_stoppedArrivalSum h mh T Z mZ
  have mu h (mh : Measurable (Function.uncurry h)) : Measurable (U h) :=
    measurable_windowSum (fun i => (hY i).measurable) mh
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (mx g mg).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (mu g mg).aemeasurable f.continuous.aestronglyMeasurable]
  have left := integral_test_limit P (fun n => X (G.approx n)) (X g) (fun n => mx _ (G.measurable n))
    (fun w => tendsto_finset_sum _ fun j _ => G.limit _ _) f
  have right := integral_test_limit R (fun n => U (G.approx n)) (U g) (fun n => mu _ (G.measurable n))
    (fun w => tendsto_finset_sum _ fun j _ => G.limit _ _) f
  apply tendsto_nhds_unique left
  apply right.congr
  intro n
  have law' := canonical_window_sum_law P Q μ Z mZ ind law T hT Y hY indY (G.approx n)
    (G.measurable n) (G.time_continuous n) 1 (fun t x => by
      rw [Real.norm_of_nonneg (G.bounded n t x).1]; exact (G.bounded n t x).2)
  change P.map (X _) = R.map (U _) at law'
  rw [← integral_map (mu _ (G.measurable n)).aemeasurable f.continuous.aestronglyMeasurable,
    ← law',integral_map (mx _ (G.measurable n)).aemeasurable f.continuous.aestronglyMeasurable]

def stoppedCount {D : Type*} (B : Set (ℝ × D)) (T : ℝ) (z : ℕ → ℝ × D) : ℕ :=
  stoppedArrivalSum (fun t x => B.indicator (fun _ => (1:ℕ)) (t,x)) T z

theorem measurable_stoppedCount {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {B : Set (ℝ × D)} (mb : MeasurableSet B) (T : ℝ) (Z : ℕ → Ω → ℝ × D) (mz : ∀ i, Measurable (Z i)) :
    Measurable (fun w => stoppedCount B T (fun i => Z i w)) :=
  measurable_stoppedArrivalSum (fun t x => B.indicator (fun _ => (1:ℕ)) (t,x)) (show Measurable (B.indicator (fun _ => (1:ℕ))) from measurable_const.indicator mb) T Z mz

theorem slab_count_identDistrib {Ω Ω' D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (μ : Measure D) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ × D) (mZ : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z P) (law : ∀ i, P.map (Z i) = (expMeasure 1).prod μ)
    (T : ℝ) (hT : 0 < T) (Y : ℕ → Ω' → ℝ × D)
    (hY : ∀ i, MeasurePreserving (Y i) Q (windowLocation μ 0 T)) (indY : iIndepFun Y Q)
    (B : Set D) (mb : MeasurableSet B) (l h : D → ℝ) (ml : Measurable l) (mh : Measurable h) :
    let A := markedSlab B l h
    IdentDistrib (fun w => (stoppedCount A T (fun i => Z i w):ℝ))
      (fun z => (windowCount Y A z:ℝ)) P (Q.prod (poissonMeasure ⟨T,hT.le⟩)) := by
  intro A
  let g := fun t x => if x ∈ B ∧ t ∈ Ioc (l x) (h x) then (1:ℝ) else 0
  have mA := measurable_markedSlab mb ml mh
  have mg : Measurable (Function.uncurry g) :=
    Measurable.ite mA measurable_const measurable_const
  refine ⟨((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measurable_stoppedCount mA T Z mZ)).aemeasurable,
    ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (measurable_windowCount (fun i => (hY i).measurable) mA)).aemeasurable,?_⟩
  have eq := canonical_weight_limit_law P Q μ Z mZ ind law T hT Y hY indY g mg (slab_weight_limit l h ml mh B mb)
  have cast (z : ℝ × D) : ((A.indicator (fun _ => (1:ℕ)) z : ℕ):ℝ) = g z.1 z.2 := by
    by_cases hz : z ∈ A
    · have hit : z.2 ∈ B ∧ z.1 ∈ Ioc (l z.2) (h z.2) := hz
      simp only [g,if_pos hit,indicator_of_mem hz,Nat.cast_one]
    · have miss : ¬ (z.2 ∈ B ∧ z.1 ∈ Ioc (l z.2) (h z.2)) := hz
      simp only [g,if_neg miss,indicator_of_not_mem hz,Nat.cast_zero]
  simpa only [stoppedCount,stoppedArrivalSum,windowCount,Nat.cast_sum,cast,windowSum,Function.uncurry_apply_pair] using eq

end
end ExtremalQR.PointProcess
