import ExtremalQR.IntensityGrid
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! A finite collection of criterion integrals is one vector-valued sum.
We approximate each summand by a constant on each marked cell. Its total
approximation error is bounded by the mesh error times the number of
points in the window. -/
open Filter Set MeasureTheory ProbabilityTheory Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace ExtremalQR.PointProcess
noncomputable section

/-- Sum the contributions of the locations in a finite observation row. -/
def windowSum {Ω E V : Type*} [AddCommMonoid V] (Y : ℕ → Ω → E) (g : E → V) (z : Ω × ℕ) : V :=
  ∑ i ∈ Finset.range z.2, g (Y i z.1)

theorem measurable_windowSum {Ω E V : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddCommMonoid V] [MeasurableSpace V] [MeasurableAdd₂ V] {Y : ℕ → Ω → E}
    (hY : ∀ i, Measurable (Y i)) {g : E → V} (hg : Measurable g) :
    Measurable (windowSum Y g) := by
  apply measurable_from_prod_countable
  intro n
  change Measurable (fun w => ∑ i ∈ Finset.range n, g (Y i w))
  exact Finset.measurable_sum _ fun i _ => hg.comp (hY i)

theorem windowSum_cells {Ω E I V : Type*} [Fintype I] [AddCommMonoid V]
    (Y : ℕ → Ω → E) (B : I → Set E) (v : I → V) (z : Ω × ℕ) :
    windowSum Y (fun y => ∑ j, (B j).indicator (fun _ => v j) y) z =
      ∑ j, windowCount Y (B j) z • v j := by
  classical
  unfold windowSum windowCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Y i z.1 ∈ B j <;> simp [h]

theorem window_norm_bound {Ω E V : Type*} [NormedAddCommGroup V]
    (Y : ℕ → Ω → E) (g : E → V) (W : Set E) (H : ℝ)
    (hg : ∀ y, ‖g y‖ ≤ W.indicator (fun _ => H) y) (z : Ω × ℕ) :
    ‖windowSum Y g z‖ ≤ H * windowCount Y W z := by
  classical
  apply (norm_sum_le _ _).trans
  simp only [windowCount,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply (hg _).trans_eq
  by_cases h : Y i z.1 ∈ W <;> simp [h]

theorem window_error_bound {Ω E V : Type*} [NormedAddCommGroup V]
    (Y : ℕ → Ω → E) (g h : E → V) (W : Set E) (η : ℝ)
    (approx : ∀ y, ‖g y - h y‖ ≤ W.indicator (fun _ => η) y) (z : Ω × ℕ) :
    ‖windowSum Y g z - windowSum Y h z‖ ≤ η * windowCount Y W z := by
  have b := window_norm_bound Y (fun y => g y - h y) W η approx z
  simpa only [windowSum,Finset.sum_sub_distrib] using b

/-- On bounded count events both sums lie on a compact ball. Uniform
continuity there gives a single precision for approximating all summands.
For larger counts their first moment controls the error. -/
theorem compact_test_estimate {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    (f : V →ᵇ ℝ) {H ε : ℝ} (hH : 0 ≤ H) (he : 0 < ε) :
    ∃ η > 0, ∀ (x y : V) (c : ℝ), 0 ≤ c → ‖x‖ ≤ H*c → ‖x-y‖ ≤ η*c →
       |f x-f y| ≤ ε + ε*c := by
  let K := (2*‖f‖+1)/ε
  have hK : 0 < K := div_pos (by positivity) he
  let R := (H+1)*K
  obtain ⟨d,hd,cont⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:V) R).uniformContinuousOn_of_continuous f.continuous.continuousOn) ε he
  let η := min 1 (d/(K+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hd (by linarith))
  refine ⟨η,hη,?_⟩
  intro x y c hc bound diff
  by_cases small : c ≤ K
  · have etaK : η*K < d :=
      calc
        _ < η*(K+1) := mul_lt_mul_of_pos_left (by linarith) hη
        _ ≤ d := (le_div_iff₀ (by linarith : 0<K+1)).mp (min_le_right _ _)
    have ec := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (d/(K+1))) hc
    have hcK : H*c ≤ H*K := mul_le_mul_of_nonneg_left small hH
    have xb : x ∈ closedBall (0:V) R := by
      simp only [mem_closedBall,dist_zero_right,R]
      nlinarith
    have yb : y ∈ closedBall (0:V) R := by
      have triangle := norm_le_norm_add_norm_sub x y
      simp only [mem_closedBall,dist_zero_right,R]
      dsimp [η] at diff
      nlinarith
    have dxy : dist x y < d := by
      rw [dist_eq_norm]
      exact diff.trans_lt ((mul_le_mul_of_nonneg_left small hη.le).trans_lt etaK)
    exact (le_of_lt (cont _ xb _ yb dxy)).trans (by nlinarith)
  · have big := (div_lt_iff₀ he).mp (lt_of_not_ge small)
    have bound' := (abs_sub (f x) (f y)).trans
      (add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y))
    linarith

theorem integral_test_error {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : V →ᵇ ℝ) {x y : Ω → V} (mx : Measurable x) (my : Measurable y)
    {c : Ω → ℝ} (ic : Integrable c P) (ε : ℝ)
    (point : ∀ w, |f (x w) - f (y w)| ≤ ε + ε * c w) :
    |(∫ w, f (x w) ∂P) - ∫ w, f (y w) ∂P| ≤ ε + ε*(∫ w, c w ∂P) := by
  have integ (z : Ω → V) (mz : Measurable z) : Integrable (fun w => f (z w)) P :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp mz).aestronglyMeasurable
      (.of_forall fun w => f.norm_coe_le_norm _)
  rw [← integral_sub (integ x mx) (integ y my), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ w, ε + ε*c w ∂P := integral_mono ((integ x mx).sub (integ y my)).norm
      ((integrable_const _).add (ic.const_mul _)) point
    _ = _ := by rw [integral_add (integrable_const _) (ic.const_mul _), integral_const_mul]; simp

/-- The step functions use only marked cells for which joint count convergence
is known. A simultaneous approximation of all coordinates gives their joint
weak convergence, including all the integrals in (9.35) on a finite window. -/
theorem window_integrals_limit {Ω Ω' E V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (r : ℝ≥0) (Z : ℕ → ℕ → Ω → E) (hZ : ∀ n i, Measurable (Z n i))
    (Y : ℕ → Ω' → E) (hY : ∀ i, Measurable (Y i)) (W : Set E) (hW : MeasurableSet W)
    (g : E → V) (hg : Measurable g) (H : ℝ) (hH : 0 ≤ H)
    (bound : ∀ y, ‖g y‖ ≤ W.indicator (fun _ => H) y)
    (C : ℝ) (mean : ∀ᶠ n in atTop, (∫ w, (windowCount (Z n) W (w,n) : ℝ) ∂P) ≤ C)
    (S : (k : ℕ) → (Fin k → Set E) → Prop)
    (counts : ∀ k B, S k B → ∀ (f : (Fin k → ℕ) → ℝ) M, (∀ v, |f v| ≤ M) →
      Tendsto (fun n => ∫ w, f (fun j => windowCount (Z n) (B j) (w,n)) ∂P) atTop
        (𝓝 (∫ z, f (fun j => windowCount Y (B j) z) ∂Q.prod (poissonMeasure r))))
    (steps : ∀ η > 0, ∃ (k : ℕ) (B : Fin k → Set E) (v : Fin k → V),
      S k B ∧ (∀ j, MeasurableSet (B j)) ∧ ∀ y,
      ‖g y - ∑ j, (B j).indicator (fun _ => v j) y‖ ≤ W.indicator (fun _ => η) y)
    (f : V →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, f (windowSum (Z n) g (w,n)) ∂P) atTop
      (𝓝 (∫ z, f (windowSum Y g z) ∂Q.prod (poissonMeasure r))) := by
  classical
  let target := Q.prod (poissonMeasure r)
  let b := max (max C 0) (∫ z, (windowCount Y W z : ℝ) ∂target)
  have hb : 0 ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let tol := ε/(4*(1+b))
  have htol : 0 < tol := div_pos hε (by positivity)
  have budget : tol + tol*b = ε/4 := by dsimp [tol]; field_simp; ring
  obtain ⟨η,hη,error⟩ := compact_test_estimate f hH htol
  obtain ⟨k,B,v,ok,meas,acc⟩ := steps η hη
  let h := fun y => ∑ j, (B j).indicator (fun _ => v j) y
  have mh : Measurable h := Finset.measurable_sum _ (fun j _ => measurable_const.indicator (meas j))
  let test := fun u : Fin k → ℕ => f (∑ j, u j • v j)
  have middle := counts k B ok test ‖f‖ (fun u => f.norm_coe_le_norm _)
  let X := fun n w => windowSum (Z n) g (w,n)
  let X' := fun n w => windowSum (Z n) h (w,n)
  let T := windowSum Y g
  let T' := windowSum Y h
  have target_err : |(∫ z, f (T z) ∂target) - ∫ z, f (T' z) ∂target| ≤ ε/4 := by
    have e := integral_test_error target f (measurable_windowSum hY hg) (measurable_windowSum hY mh)
      (integrable_windowCount Q r hY hW) tol (fun z =>
      error _ _ _ (Nat.cast_nonneg _) (window_norm_bound Y g W H bound z) (window_error_bound Y g h W η acc z))
    exact e.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right _ _) htol.le) _).trans_eq budget)
  have sample_err (n) : |(∫ w, f (X n w) ∂P) - ∫ w, f (X' n w) ∂P| ≤
      tol + tol*(∫ w, (windowCount (Z n) W (w,n) : ℝ) ∂P) :=
    integral_test_error P f ((measurable_windowSum (hZ n) hg).comp (measurable_id.prodMk measurable_const))
      ((measurable_windowSum (hZ n) mh).comp (measurable_id.prodMk measurable_const))
      (integrable_fixed_count P (hZ n) hW n) tol (fun w => error _ _ _ (Nat.cast_nonneg _)
        (window_norm_bound (Z n) g W H bound (w,n)) (window_error_bound (Z n) g h W η acc (w,n)))
  filter_upwards [mean,Metric.tendsto_nhds.mp middle (ε/3) (by positivity)] with n hmean near
  have sn := (sample_err n).trans ((add_le_add_left (mul_le_mul_of_nonneg_left
    (hmean.trans ((le_max_left _ _).trans (le_max_left _ _))) htol.le) _).trans_eq budget)
  have center : dist (∫ w, f (X' n w) ∂P) (∫ z, f (T' z) ∂target) < ε/3 := by
    simpa only [X',T',h,test,windowSum_cells,target] using near
  have tri := dist_triangle4 (∫ w, f (X n w) ∂P) (∫ w, f (X' n w) ∂P)
    (∫ z, f (T' z) ∂target) (∫ z, f (T z) ∂target)
  rw [dist_comm (∫ z, f (T' z) ∂target)] at tri
  change dist (∫ w, f (X n w) ∂P) (∫ z, f (T z) ∂target) < ε
  simp only [Real.dist_eq] at center tri ⊢
  linarith only [sn, target_err, center, tri, hε]

end
end ExtremalQR.PointProcess
