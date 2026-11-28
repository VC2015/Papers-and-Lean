import ExtremalQR.HingeRectangleGrid
import ExtremalQR.WindowIntegrals

/-! Joint integral convergence on a half-open normalized response window.
The target row can stop at a random arrival index. -/
open Filter Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction Classical
namespace ExtremalQR.PointProcess
noncomputable section

set_option maxHeartbeats 900000 in
theorem chart_integral_limit {Ω Ω' D V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Z : ℕ → ℕ → Ω → ℝ × D) (mZ : ∀ n i, Measurable (Z n i))
    (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i)) (N : Ω' → ℕ) (mN : Measurable N)
    (h : ℝ → ℝ) (mh : StrictMono h) (ch : Continuous h) {l u : ℝ} (lu : l < u)
    (g : ℝ × D → V) (cg : Continuous g) :
    let W := Ioc (h l) (h u) ×ˢ (univ : Set D)
    let stop := fun w => (w,N w)
    ∀ C : ℝ, (∀ᶠ n in atTop, (∫ w, (windowCount (Z n) W (w,n):ℝ) ∂P) ≤ C) →
    Integrable (fun w => (windowCount Y W (stop w):ℝ)) Q →
    (∀ n k (b : Fin n × Fin k → MarkedBand D) (v : Fin n × Fin k → V),
      Pairwise (fun i j => Disjoint ((b i).region h) ((b j).region h)) →
      (∀ j, (b j).hi ≤ u) → ∀ f : V →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (Z n) (bandStep b h v) (w,n)) ∂P) atTop
        (𝓝 (∫ w, f (windowSum Y (bandStep b h v) (stop w)) ∂Q))) →
    ∀ f : V →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (Z n) (W.indicator g) (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (windowSum Y (W.indicator g) (stop w)) ∂Q)) := by
  classical
  intro W stop C mean integ steps f
  obtain ⟨H,bound⟩ := ((isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set D))).image_of_continuousOn
    cg.norm.continuousOn : IsCompact ((fun z => ‖g z‖) '' (Icc (h l) (h u) ×ˢ univ))).bddAbove
  have normW (z) : ‖W.indicator g z‖ ≤ W.indicator (fun _ => max H 0) z := by
    by_cases hz : z ∈ W
    · simp only [indicator_of_mem hz]
      exact (bound ⟨z,⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩,rfl⟩).trans (le_max_left _ _)
    · simp [hz]
  have mw : MeasurableSet W := measurableSet_Ioc.prod MeasurableSet.univ
  have mg := cg.measurable.indicator mw
  let U := max (max C 0) (∫ w, (windowCount Y W (stop w):ℝ) ∂Q)
  have hU : 0 ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε/(4*(1+U))
  have ht : 0 < t := div_pos he (by positivity)
  have budget : t+t*U = ε/4 := by dsimp [t]; field_simp; ring
  obtain ⟨η,hη,est⟩ := compact_test_estimate f (le_max_right H 0) ht
  obtain ⟨n,k,b,v,dis,cap,err⟩ := chart_rectangle_approx h mh ch lu g cg hη
  let s := bandStep b h v
  have ms : Measurable s := Finset.measurable_sum _ (fun j _ => measurable_const.indicator
    (((b j).rows (fun _ => h)).meas 0))
  have acc (z) : ‖W.indicator g z - s z‖ ≤ W.indicator (fun _ => η) z := by
    simpa [W,Set.indicator_apply,Set.mem_prod] using err z
  have sample (i : ℕ) : |(∫ w, f (windowSum (Z i) (W.indicator g) (w,i)) ∂P) - ∫ w, f (windowSum (Z i) s (w,i)) ∂P| ≤ t+t*(∫ w, (windowCount (Z i) W (w,i):ℝ) ∂P) := integral_test_error P f
    ((measurable_windowSum (mZ i) mg).comp (measurable_id.prodMk (measurable_const)))
    ((measurable_windowSum (mZ i) ms).comp (measurable_id.prodMk measurable_const))
    (integrable_fixed_count P (mZ i) mw i) t (fun w => est _ _ _ (Nat.cast_nonneg _) (window_norm_bound (Z i) _ W _ normW (w,i)) (window_error_bound (Z i) _ s W _ acc (w,i)))
  have target := integral_test_error Q f ((measurable_windowSum mY mg).comp (measurable_id.prodMk mN))
    ((measurable_windowSum mY ms).comp (measurable_id.prodMk mN)) integ t (fun w => est _ _ _ (Nat.cast_nonneg _) (window_norm_bound Y _ W _ normW (stop w)) (window_error_bound Y _ s W _ acc (stop w)))
  have mid := steps n k b v dis cap f
  filter_upwards [mean,Metric.tendsto_nhds.mp mid (ε/3) (by positivity)] with i hi near
  have small (a : ℝ) (ha : a ≤ U) : t+t*a ≤ ε/4 := (add_le_add_left (mul_le_mul_of_nonneg_left ha ht.le) _).trans_eq budget
  have h1 := (sample i).trans (small _ (hi.trans ((le_max_left _ _).trans (le_max_left _ _))))
  have h2 := target.trans (small _ (le_max_right _ _))
  let X := fun g => ∫ w, f (windowSum (Z i) g (w,i)) ∂P
  let T := fun g => ∫ w, f (windowSum Y g (stop w)) ∂Q
  change dist (X s) (T s) < ε/3 at near
  change |X (W.indicator g)-X s| ≤ _ at h1
  change |T (W.indicator g)-T s| ≤ _ at h2
  change dist (X (W.indicator g)) (T (W.indicator g)) < ε
  have tri := dist_triangle4 (X (W.indicator g)) (X s) (T s) (T (W.indicator g))
  rw [dist_comm (T s)] at tri
  simp only [Real.dist_eq] at near tri ⊢
  linarith only [tri,h1,h2,near,he]
end
end ExtremalQR.PointProcess
