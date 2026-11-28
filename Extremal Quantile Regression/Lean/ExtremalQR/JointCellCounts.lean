import ExtremalQR.CountCollisions

/-! For fixed marked sets, refine their cells until the sum of squared
intensities is small. The coarse counts can then be read from the occupied
fine cells with high probability. This proves a finite-dimensional version of
the void-probability criterion used in Lemma 9.3. -/
open Filter Set MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess

/-- A finite partition used to recover a fixed collection of counts. The
sample may have dependent observations. Its expected counts and its void
probabilities on unions are the quantities in (9.38) and (9.39). -/
structure CountRefinement {Ω Ω' J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (X : ℕ → Ω → J → ℕ) (Y : Ω' → J → ℕ) where
  cells : ℕ
  empirical : ℕ → Ω → Fin cells → ℕ
  limit : Ω' → Fin cells → ℕ
  aggregate : (Fin cells → ℕ) → J → ℕ
  sample_eq : ∀ n w, aggregate (empirical n w) = X n w
  limit_eq : ∀ w, aggregate (limit w) = Y w
  mass : Fin cells → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  measurable_empirical : ∀ n i, Measurable (fun w => empirical n w i)
  measurable_limit : ∀ i, Measurable (fun w => limit w i)
  integrable_empirical : ∀ n i, Integrable (fun w => (empirical n w i : ℝ)) P
  integrable_limit : ∀ i, Integrable (fun w => (limit w i : ℝ)) Q
  mean : ∀ i, Tendsto (fun n => ∫ w, (empirical n w i : ℝ) ∂P) atTop (𝓝 (mass i))
  target_mean : ∀ i, (∫ w, (limit w i : ℝ) ∂Q) = mass i
  void : ∀ s : Finset (Fin cells), Tendsto (fun n => P.real {w | ∀ i ∈ s, empirical n w i = 0})
    atTop (𝓝 (Q.real {w | ∀ i ∈ s, limit w i = 0}))
  target_void : ∀ i, Q.real {w | limit w i = 0} = Real.exp (-mass i)

/-- Convergence for every bounded function of the fixed count vector. In
particular this gives every joint count probability and the joint weak law. -/
theorem joint_counts_of_void_mean {Ω Ω' J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → J → ℕ) (Y : Ω' → J → ℕ)
    (fine : ∀ δ > 0, ∃ G : CountRefinement P Q X Y, ∑ i, (G.mass i)^2 < δ)
    (f : (J → ℕ) → ℝ) (M : ℝ) (bounded : ∀ c, |f c| ≤ M) :
    Tendsto (fun n => ∫ w, f (X n w) ∂P) atTop (𝓝 (∫ w, f (Y w) ∂Q)) := by
  classical
  have hM : 0 ≤ M := (abs_nonneg _).trans (bounded fun _ => 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0 < 4*(M+1) := by positivity
  obtain ⟨G, small⟩ := fine (ε/(4*(M+1))) (div_pos hε hpos)
  let test := fun v => f (G.aggregate v)
  let A := fun n (i : Fin G.cells) => {w | G.empirical n w i = 0}
  let B := fun i : Fin G.cells => {w | G.limit w i = 0}
  let coarse := fun s => test (occupied s)
  have ma n i : MeasurableSet (A n i) := (G.measurable_empirical n i) (measurableSet_singleton 0)
  have mb i : MeasurableSet (B i) := (G.measurable_limit i) (measurableSet_singleton 0)
  have assembled := void_grid_limit P Q A B ma mb G.void coarse
  let err := ∑ i, (G.mass i - (1-Real.exp (-G.mass i)))
  have half : err ≤ (∑ i, (G.mass i)^2)/2 := by
    simp only [err,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => poisson_cell_loss (G.nonneg i)
  have bound : (2*M)*err < ε/4 := by
    have hsum : 0 ≤ ∑ i, (G.mass i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h := (lt_div_iff₀ hpos).mp small
    nlinarith [mul_le_mul_of_nonneg_left half (show 0 ≤ 2*M by positivity)]
  let loss := fun n => ∑ i, ((∫ w, (G.empirical n w i : ℝ) ∂P) - (1-P.real (A n i)))
  have hloss : Tendsto loss atTop (𝓝 err) := by
    apply tendsto_finset_sum
    intro i _
    have hvoid := G.void {i}
    simp [G.target_void] at hvoid
    exact (G.mean i).sub (tendsto_const_nhds.sub hvoid)
  have btest : ∀ a, |test a| ≤ M := fun a => bounded _
  have limit_err := count_occupancy_error Q G.limit G.measurable_limit G.integrable_limit test M btest
  simp only [G.target_mean, G.target_void] at limit_err
  change |(∫ w, test (G.limit w) ∂Q) - (∫ w, coarse (voidSet B w) ∂Q)| ≤ (2*M)*err at limit_err
  have approx := ((hloss.const_mul (2*M)).eventually_lt_const bound)
  filter_upwards [approx, Metric.tendsto_nhds.mp assembled (ε/2) (by positivity)] with n hsmall hn
  have sample_err := count_occupancy_error P (G.empirical n) (G.measurable_empirical n)
    (G.integrable_empirical n) test M btest
  change |(∫ w, test (G.empirical n w) ∂P) - ∫ w, coarse (voidSet (A n) w) ∂P| ≤ (2*M)*loss n at sample_err
  have tri := dist_triangle4 (∫ w, test (G.empirical n w) ∂P) (∫ w, coarse (voidSet (A n) w) ∂P)
    (∫ w, coarse (voidSet B w) ∂Q) (∫ w, test (G.limit w) ∂Q)
  rw [dist_comm (∫ w, coarse (voidSet B w) ∂Q)] at tri
  simp only [Real.dist_eq] at tri hn ⊢
  have hgoal : |(∫ w, test (G.empirical n w) ∂P) - ∫ w, test (G.limit w) ∂Q| < ε := by
    linarith only [tri, sample_err, hsmall, hn, limit_err, bound]
  simpa only [test, G.sample_eq, G.limit_eq] using hgoal

end ExtremalQR.PointProcess
