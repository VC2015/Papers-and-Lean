import ExtremalQR.JointRegression
import ExtremalQR.FeasibleRegression

/-! A finite collection of feasible normalizations preserves the joint Gaussian
limit. Tightness of the coefficient vector and consistency of each scale suffice,
even when all scales are estimated from the same sample. -/
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
private abbrev V (d : ℕ) := Fin d → ℝ

theorem joint_random_scale {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {k : ℕ} (P : ProbabilityMeasure Ω) (z : ℕ → Ω → Fin k → E) (a : ℕ → Ω → Fin k → ℝ)
    (mz : ∀ n, Measurable (z n)) (ma : ∀ n i, Measurable (fun w => a n w i))
    (ν : ProbabilityMeasure (Fin k → E)) (hz : Tendsto (fun n => P.map (mz n).aemeasurable) atTop (𝓝 ν))
    (ha : ∀ i, Converges P.toMeasure (fun n w => a n w i) 1) :
    let y := fun n w i => a n w i • z n w i
    ∃ my : ∀ n, Measurable (y n), Tendsto (fun n => P.map (my n).aemeasurable) atTop (𝓝 ν) := by
  intro y
  have my n : Measurable (y n) := measurable_pi_lambda _ fun i =>
    (ma n i).smul ((measurable_pi_apply i).comp (mz n))
  refine ⟨my,ExtremalQR.StochasticArgmin.weak_of_close P y z my mz ν hz (jointly_close _ _ _ ?_)⟩
  have tight := ExtremalQR.StochasticArgmin.tight_of_weak P z mz ν hz
  intro i r hr
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  have hη' : 0 < η/2 := ENNReal.div_pos_iff.mpr ⟨hη.ne',by norm_num⟩
  obtain ⟨M,hM,ht⟩ := tight (η/2) hη'
  have prob := (ha i (r/M) (div_pos hr hM)).eventually_le_const hη'
  apply eventually_atTop.mp
  filter_upwards [ht,prob] with n hn hp
  apply (measure_mono _).trans ((measure_union_le (μ := P.toMeasure)
    {w | M ≤ ‖z n w‖} {w | r/M ≤ dist (a n w i) 1}).trans (by simpa using add_le_add hn hp))
  intro w hw
  by_contra h
  have h₁ : ‖z n w‖ < M := lt_of_not_ge fun h' => h (Or.inl h')
  have h₂ : |a n w i-1| < r/M := lt_of_not_ge fun h' => h (Or.inr h')
  have eq : dist (y n w i) (z n w i) = |a n w i-1| *‖z n w i‖ := by
    rw [dist_eq_norm,show y n w i-z n w i = (a n w i-1) • z n w i by simp [y,sub_smul],norm_smul,Real.norm_eq_abs]
  exact (not_lt_of_ge hw) (eq ▸ ((mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (z n w) i).trans h₁.le) (abs_nonneg _)).trans_lt ((lt_div_iff₀ hM).mp h₂)))

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]

/-- Theorem 5.1. The two normalizations give the same joint Gaussian law.
The ratio of scales uses the actual fitted spacing at the observed design
mean. A singleton collection gives the single-level limit. -/
theorem theorem_5_1 (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    {d k : ℕ} (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (l : Fin k → ℝ) (hl : ∀ i, 0 < l i) (mq : ∀ i n, Measurable (fun x => q x (S.p n*l i)))
    {m : ℝ} (hm : 1 < m) (mq' : ∀ i n, Measurable (fun x => q x (S.p n*l i*m)))
    (β : ℝ → V d) (hβ : ∀ i n x, q x (S.p n*l i) = designFunctional (row x) (β (S.p n*l i)))
    (hβ' : ∀ i n x, q x (S.p n*l i*m) = designFunctional (row x) (β (S.p n*l i*m)))
    (fit fit' : Fin k → ℕ → Ω → V d) (mf : ∀ i n, Measurable (fit i n)) (mf' : ∀ i n, Measurable (fit' i n))
    (minim : ∀ i n w t, ∑ j, Extreme.checkLoss (S.p n*l i)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit i n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*l i) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    (minim' : ∀ i n w t, ∑ j, Extreme.checkLoss (S.p n*l i*m)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit' i n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*l i*m) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    (spacing : ∀ i, ∀ᶠ n in atTop, Q (m*(S.p n*l i))-Q (S.p n*l i) =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*l i*m)-β (S.p n*l i))) :
    let I := (@finProdFinEquiv k d).symm
    let D := fun u v => (∫ x, row x (I u).2*row x (I v).2 ∂μ)*
      min (l (I u).1) (l (I v).1)/Real.sqrt (l (I u).1*l (I v).1)
    let c := ExtremalQR.Intermediate.curvature m ξ
    let y := fun n w i => (Real.sqrt ((S.p n*l i)*S.T n)/
      designFunctional (S.meanRow row n w) (fit' i n w-fit i n w)) • (fit i n w-β (S.p n*l i))
    let A := fun n i => Real.sqrt ((S.p n*l i)*S.T n)/
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (m*(S.p n*l i))-β (S.p n*l i))
    let C := fun n w i => Real.sqrt ((S.p n*l i)*S.T n)/
      designFunctional (S.meanRow row n w) (fit' i n w-fit i n w)
    let z := fun n w i => A n i • (fit i n w-β (S.p n*l i))
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ t, H t t = ∫ x, (∑ j, row x j*t j)^2/(K x)^ξ ∂μ) ∧
      ∃ G : ProbabilityMeasure (V (k*d)),
      (∀ t : V (k*d), (∫ v : V (k*d), Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      (∀ i, Converges P.toMeasure (fun n w => A n i/C n w i) 1) ∧
      (∃ mz : ∀ n, Measurable (z n), Tendsto (fun n => P.map (mz n).aemeasurable) atTop
        (𝓝 (G.map (continuous_blockInverse (k := k) H c).measurable.aemeasurable))) ∧
      ∃ my : ∀ n, Measurable (y n), Tendsto (fun n => P.map (my n).aemeasurable) atTop
        (𝓝 (G.map (continuous_blockInverse (k := k) H c).measurable.aemeasurable)) := by
  intro I D c y A₀ C₀ z₀
  let L := fun i => S.atLevel (l i) (hl i) (mq i)
  let X₀ := fun j => ∫ x, row x j ∂μ
  let gap := fun n i => designFunctional X₀ (β (m*(S.p n*l i))-β (S.p n*l i))
  let A := fun n i => (L i).rootCount n/gap n i
  let est := fun n w i => designFunctional (S.meanRow row n w) (fit' i n w-fit i n w)
  let C := fun n w i => (L i).rootCount n/est n w i
  let a := fun n w i => (A n i/C n w i)⁻¹
  let z := fun n w i => A n i • (fit i n w-β (S.p n*l i))
  have hs (i) : ∀ᶠ n in atTop, Q (m*(S.p n*l i))-Q (S.p n*l i) = gap n i := by
    simpa only [gap,X₀,mul_comm m (S.p _ * l i)] using spacing i
  obtain ⟨H,hH,G,hG,mz,hz⟩ := S.iid_joint_intermediate_regression row meas mK B bound rank l hl mq
    β hβ fit mf minim hm X₀ hs
  have ma n i : Measurable (fun w => a n w i) := by
    have mm (j : Fin d) : Measurable (fun w => S.meanRow row n w j) := by
      exact (Finset.measurable_sum _ fun u _ => (meas j).comp (measurable_fst.comp (S.measurable n u))).div_const _
    have me : Measurable (fun w => est n w i) := by
      simp only [est,designFunctional_apply,Pi.sub_apply]
      exact Finset.measurable_sum _ fun j _ => (mm j).mul
        (((measurable_pi_apply j).comp (mf' i n)).sub ((measurable_pi_apply j).comp (mf i n)))
    exact (measurable_const.div (measurable_const.div me)).inv
  have ratio (i) : Converges P.toMeasure (fun n w => A n i/C n w i) 1 := by
    have hf := ((L i).iid_feasible_regression row meas mK B bound rank hm (mq' i) β (hβ i) (hβ' i)
      (fit i) (fit' i) (mf i) (mf' i) (minim i) (minim' i) (spacing i)).1
    simpa only [A,C,est,gap,X₀,atLevel,mul_comm m (S.p _*l i)] using hf
  have ha (i) : Converges P.toMeasure (fun n w => a n w i) 1 := by
    simpa only [a,inv_one] using map_const (ratio i) (g := fun u : ℝ => u⁻¹) (continuousAt_inv₀ one_ne_zero)
  obtain ⟨my',hy⟩ := joint_random_scale P z a mz ma _ hz ha
  have my n : Measurable (y n) := measurable_pi_lambda _ fun i => by
    have mm (j : Fin d) : Measurable (fun w => S.meanRow row n w j) :=
      (Finset.measurable_sum _ fun u _ => (meas j).comp (measurable_fst.comp (S.measurable n u))).div_const _
    have me : Measurable (fun w => est n w i) := by
      simp only [est,designFunctional_apply,Pi.sub_apply]
      exact Finset.measurable_sum _ fun j _ => (mm j).mul
        (((measurable_pi_apply j).comp (mf' i n)).sub ((measurable_pi_apply j).comp (mf i n)))
    exact (measurable_const.div me).smul ((mf i n).sub (measurable_const (a := β (S.p n*l i))))
  refine ⟨H,hH,G,hG,ratio,⟨mz,hz⟩,my,hy.congr' ?_⟩
  have nonzero i : ∀ᶠ n in atTop, A n i ≠ 0 := by
    filter_upwards [hs i,(L i).densities.gap_positive (L i).small hm,(L i).rootCount_tendsto.eventually_gt_atTop 0] with n hh hg hr
    exact div_ne_zero hr.ne' (hh ▸ hg.ne')
  filter_upwards [eventually_all.mpr nonzero] with n hn
  apply Subtype.ext
  apply Measure.map_congr
  apply ae_of_all
  intro w
  ext i j
  change (a n w i • (A n i • (fit i n w-β (S.p n*l i)))) j =
    (C n w i • (fit i n w-β (S.p n*l i))) j
  rw [smul_smul,show a n w i*A n i = C n w i by simp [a,div_eq_mul_inv,mul_assoc,hn i,mul_left_comm,mul_comm]]

/-- Feasible joint law, retained as a separate conclusion for existing callers. -/
theorem iid_feasible_joint_regression (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    {d k : ℕ} (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (l : Fin k → ℝ) (hl : ∀ i, 0 < l i) (mq : ∀ i n, Measurable (fun x => q x (S.p n*l i)))
    {m : ℝ} (hm : 1 < m) (mq' : ∀ i n, Measurable (fun x => q x (S.p n*l i*m)))
    (β : ℝ → V d) (hβ : ∀ i n x, q x (S.p n*l i) = designFunctional (row x) (β (S.p n*l i)))
    (hβ' : ∀ i n x, q x (S.p n*l i*m) = designFunctional (row x) (β (S.p n*l i*m)))
    (fit fit' : Fin k → ℕ → Ω → V d) (mf : ∀ i n, Measurable (fit i n)) (mf' : ∀ i n, Measurable (fit' i n))
    (minim : ∀ i n w t, ∑ j, Extreme.checkLoss (S.p n*l i)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit i n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*l i) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    (minim' : ∀ i n w t, ∑ j, Extreme.checkLoss (S.p n*l i*m)
        ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) (fit' i n w)) ≤
      ∑ j, Extreme.checkLoss (S.p n*l i*m) ((S.Z n j w).2-designFunctional (row (S.Z n j w).1) t))
    (spacing : ∀ i, ∀ᶠ n in atTop, Q (m*(S.p n*l i))-Q (S.p n*l i) =
      designFunctional (fun j => ∫ x, row x j ∂μ) (β (S.p n*l i*m)-β (S.p n*l i))) :
    let I := (@finProdFinEquiv k d).symm
    let D := fun u v => (∫ x, row x (I u).2*row x (I v).2 ∂μ)*
      min (l (I u).1) (l (I v).1)/Real.sqrt (l (I u).1*l (I v).1)
    let c := ExtremalQR.Intermediate.curvature m ξ
    let y := fun n w i => (Real.sqrt ((S.p n*l i)*S.T n)/
      designFunctional (S.meanRow row n w) (fit' i n w-fit i n w)) • (fit i n w-β (S.p n*l i))
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ t, H t t = ∫ x, (∑ j, row x j*t j)^2/(K x)^ξ ∂μ) ∧
      ∃ G : ProbabilityMeasure (V (k*d)),
      (∀ t : V (k*d), (∫ v : V (k*d), Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      ∃ my : ∀ n, Measurable (y n), Tendsto (fun n => P.map (my n).aemeasurable) atTop
        (𝓝 (G.map (continuous_blockInverse (k := k) H c).measurable.aemeasurable)) := by
  intro I D c y
  obtain ⟨H,hH,G,hG,_,_,hy⟩ := S.theorem_5_1 row meas mK B bound rank l hl mq hm mq' β hβ hβ'
    fit fit' mf mf' minim minim' spacing
  exact ⟨H,hH,G,hG,hy⟩

end ExtremalQR.Curvature.IntermediateSample
