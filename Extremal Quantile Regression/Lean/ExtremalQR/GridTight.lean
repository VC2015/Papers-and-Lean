import ExtremalQR.ScoreWeak

/-! # Tightness for a finite vector of intermediate scores

Row laws and probabilities may vary with sample size. Convergence of the
coordinate variances after normalization gives a uniform bound on the
probability of leaving a compact rectangle.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace ExtremalQR.GridTight

noncomputable def normalized {Ω S : Type*} {k N : ℕ} (X : Fin N → Ω → S)
    (v : S → Fin k → ℝ) (p : ℝ) (ω : Ω) (j : Fin k) : ℝ :=
  (∑ i, v (X i ω) j) / Real.sqrt (p * N)

/-- Chebyshev's inequality for one coordinate, with its exact variance scale. -/
theorem coordinate_tail {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {k N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S)
    (X : Fin N → Ω → S) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = ν) (v : S → Fin k → ℝ) (j : Fin k)
    (mv : Measurable (fun s => v s j)) (hv : MemLp (fun s => v s j) 2 ν)
    (center : (∫ s, v s j ∂ν) = 0) {p r : ℝ} (hp : 0 < p) (hN : 0 < N) (hr : 0 < r) :
    P {ω | r ≤ |normalized X v p ω j|} ≤ ENNReal.ofReal (((∫ s, (v s j)^2 ∂ν)/p)/r^2) := by
  let Y : Fin N → Ω → ℝ := fun i ω => v (X i ω) j
  let R : Ω → ℝ := ∑ i, Y i
  let c := (Real.sqrt (p*(N:ℝ)))⁻¹
  have hy (i : Fin N) : MemLp (Y i) 2 P := by
    rw [← hlaw i] at hv
    exact hv.comp_of_map (hm i).aemeasurable
  have ymean (i : Fin N) : ∫ ω, Y i ω ∂P = 0 := by
    rw [← center, ← hlaw i, integral_map (hm i).aemeasurable mv.aestronglyMeasurable]
  have varY (i : Fin N) : variance (Y i) P = ∫ s, (v s j)^2 ∂ν := by
    rw [variance_of_integral_eq_zero (X := Y i) (mv.comp (hm i)).aemeasurable (ymean i)]
    rw [← hlaw i, integral_map (hm i).aemeasurable (mv.pow_const 2).aestronglyMeasurable]
  have hR : MemLp R 2 P := memLp_finset_sum' _ fun i _ => hy i
  have mR : ∫ ω, R ω ∂P = 0 := by
    simp only [R, Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hy i).integrable one_le_two)]
    simp [ymean]
  have vR : variance R P = N * (∫ s, (v s j)^2 ∂ν) := by
    rw [IndepFun.variance_sum (X := Y) (s := Finset.univ) (fun i _ => hy i)
      (fun i _ l _ hil => (hi.comp (fun _ s => v s j) (fun _ => mv)).indepFun hil)]
    simp [varY]
  have hnorm : c^2*(N*(∫ s, (v s j)^2 ∂ν)) = (∫ s, (v s j)^2 ∂ν)/p := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hp.ne', hn']
    ring
  have h := meas_ge_le_variance_div_sq (hR.const_mul c) hr
  rw [integral_const_mul, mR, mul_zero, variance_mul, vR, hnorm] at h
  simpa [normalized, c, R, Y, Finset.sum_apply, div_eq_inv_mul] using h

/-- Uniform tightness of the row laws follows from convergence of the
normalized coordinate variances. The conclusion allows singular covariance. -/
theorem tight_grid {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S)
    (T : ℕ → ℕ) (X : ∀ n, Fin (T n) → Ω → S) (hm : ∀ n i, Measurable (X n i))
    (hi : ∀ n, iIndepFun (X n) P) (hlaw : ∀ n i, P.map (X n i) = ν)
    (v : ℕ → S → Fin k → ℝ) (mv : ∀ n j, Measurable (fun s => v n s j))
    (hv : ∀ n j, MemLp (fun s => v n s j) 2 ν)
    (center : ∀ n j, (∫ s, v n s j ∂ν) = 0)
    (p : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hT : ∀ n, 0 < T n) (V : Fin k → ℝ)
    (hV : ∀ j, Tendsto (fun n => (∫ s, (v n s j)^2 ∂ν)/p n) atTop (𝓝 (V j))) :
    IsTightMeasureSet (range fun n => P.map (normalized (X n) (v n) (p n))) := by
  classical
  choose B hB using fun j => (hV j).bddAbove_range
  have tails (n : ℕ) (j : Fin k) (r : ℝ) (hr : 0 < r) :
      P {ω | r ≤ |normalized (X n) (v n) (p n) ω j|} ≤ ENNReal.ofReal (B j / r^2) :=
    (coordinate_tail P ν (X n) (hm n) (hi n) (hlaw n) (v n) j (mv n j) (hv n j)
      (center n j) (hp n) (hT n) hr).trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hB j (mem_range_self n)) (sq_nonneg r)))
  have mZ (n : ℕ) : Measurable (normalized (X n) (v n) (p n)) := by
    apply measurable_pi_lambda
    intro j
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun i _ => (mv n j).comp (hm n i))
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have lim : Tendsto (fun r : ℝ => ∑ j, ENNReal.ofReal (B j / r^2)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin k))]
    apply tendsto_finset_sum
    intro j _
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := B j)).div_atTop (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)))
  obtain ⟨r, hr, hεr⟩ := ((eventually_gt_atTop (0 : ℝ)).and (lim.eventually_le_const hε)).exists
  let K : Set (Fin k → ℝ) := Set.pi univ (fun _ => Icc (-r) r)
  have compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨K, compact, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (mZ n) compact.isClosed.measurableSet.compl]
  apply (measure_mono (t := ⋃ j, {ω | r ≤ |normalized (X n) (v n) (p n) ω j|}) ?_).trans
    ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun j _ => tails n j r hr)).trans hεr))
  intro ω h
  by_contra hnot
  apply h
  intro j _
  exact abs_le.mp (le_of_lt (lt_of_not_ge (fun hj => hnot (mem_iUnion.mpr ⟨j, hj⟩))))

end ExtremalQR.GridTight
