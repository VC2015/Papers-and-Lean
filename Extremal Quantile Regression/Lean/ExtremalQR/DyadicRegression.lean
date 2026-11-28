import ExtremalQR.DyadicContrast
import ExtremalQR.MeanProjection
import ExtremalQR.FittedSpacingRatios
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
private abbrev V (d : ℕ) := Fin d → ℝ
/-- The raw fitted statistic in (6.2) converges to the dyadic contrast of
the Gaussian vector in (5.7), using the paper's in-probability bias condition. -/
theorem dyadic_regression_weak {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ} [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    {Q q K ξ mode} (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    {d : ℕ} (row : X → V d) (meas : ∀ j, Measurable (fun x => row x j)) (mK : Measurable K)
    (B : Fin d → NNReal) (bound : ∀ i x, |row x i| ≤ B i)
    (rank : ∀ t : V d, t ≠ 0 → 0 < ∫ x, (∑ j, row x j*t j)^2 ∂μ)
    (mq : ∀ j n, Measurable (fun x => q x (S.p n*dyadicLevel j))) (β : ℝ → V d)
    (f : ∀ j, QuantileFit (S.atLevel (dyadicLevel j) (dyadicLevel_pos j) (mq j)) row β)
    (ref : ∀ j, ∀ᶠ n in atTop, Q (2*(S.p n*dyadicLevel j))-Q (S.p n*dyadicLevel j) =
      designFunctional (fun i => ∫ x, row x i ∂μ) (β (2*(S.p n*dyadicLevel j))-β (S.p n*dyadicLevel j))) :
    let p := fun (j : Fin 3) n w => designFunctional (S.meanRow row n w) (β (S.p n*dyadicLevel j))
    let ph := fun (j : Fin 3) n w => designFunctional (S.meanRow row n w) ((f j).coef n w)
    let t := (2:ℝ)^(-ξ)
    Converges P.toMeasure (fun n w => S.rootCount n*((p 2 n w-p 1 n w)/(p 1 n w-p 0 n w)-t)) 0 →
    let idx := (@finProdFinEquiv 3 d).symm
    let D := fun u v => (∫ x, row x (idx u).2*row x (idx v).2 ∂μ)*
      min (dyadicLevel (idx u).1) (dyadicLevel (idx v).1)/Real.sqrt (dyadicLevel (idx u).1*dyadicLevel (idx v).1)
    let c := Intermediate.curvature 2 ξ
    let y : ℕ → Ω → ℝ := fun n w => S.rootCount n*(rawPickands (fun j => ph j n w)-ξ)
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ u v, H u v = H v u) ∧ (∀ v, H v v = ∫ x, (∑ i, row x i*v i)^2/(K x)^ξ ∂μ) ∧
      ∃ G : ProbabilityMeasure (V (3*d)),
      (∀ a : V (3*d), (∫ v : V (3*d), Complex.exp ((↑(∑ j, v j*a j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (a i*a j)*D i j):ℂ)/2)) ∧
      ∃ (my : ∀ n, Measurable (y n)) (mc : Measurable (dyadicScoreContrast H c t (fun j => ∫ x, row x j ∂μ))),
        Tendsto (fun n => P.map (my n).aemeasurable) atTop (𝓝 (G.map mc.aemeasurable)) := by
  intro p ph t bias idx D c y
  let l := dyadicLevel
  let T := fun j => S.atLevel (l j) (dyadicLevel_pos j) (mq j)
  let m := fun i => ∫ x, row x i ∂μ
  let g := fun j n => designFunctional m (β (2*(S.p n*l j))-β (S.p n*l j))
  let root := fun j n => (T j).rootCount n
  let s := fun n => (S.rootCount n)⁻¹
  let Z := fun n w j => (root j n/g j n) • ((f j).coef n w-β (S.p n*l j))
  have sp : ∀ᶠ n in atTop, s n ≠ 0 := (S.rootCount_tendsto.eventually_gt_atTop 0).mono fun _ h => inv_ne_zero h.ne'
  have rt (j) n : root j n = Real.sqrt (l j)*S.rootCount n := by
    change Real.sqrt (S.p n*l j*S.T n) = _
    rw [rootCount,← Real.sqrt_mul (dyadicLevel_pos j).le]; dsimp only [l]; ring_nf
  have fitlim := S.joint_intermediate_symmetric row meas mK B bound rank l dyadicLevel_pos mq
    β (fun j => (f j).model) (fun j => (f j).coef) (fun j => (f j).measurable) (fun j => (f j).minimizes)
    (by norm_num : (1:ℝ)<2) m ref
  obtain ⟨H,sym,hm,G,gauss,mZ,weak⟩ := fitlim
  let G₁ := G.map (continuous_blockInverse (k := 3) H c).measurable.aemeasurable
  have mX n : Measurable (S.meanRow row n) := measurable_pi_lambda _ fun j =>
    (Finset.measurable_sum _ fun i _ => (meas j).comp (measurable_fst.comp (S.measurable n i))).div_const _
  let a := fun j => Real.sqrt (l j)
  let X := S.meanRow row
  let proj := fun (x : V d) (z : Fin 3 → V d) j => designFunctional x (z j)/a j
  let z := fun n w => proj (X n w) (Z n w)
  have projected := project_weak_at_mean P Z mZ G₁ weak X mX m (S.sample_mean_converges row meas B bound) a
  have mz := projected.choose
  have mp := projected.choose_spec.choose
  have hw := projected.choose_spec.choose_spec
  have mh j n : Measurable (ph j n) := by
    simp only [ph,designFunctional_apply]
    exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (mX n)).mul ((measurable_pi_apply i).comp ((f j).measurable n))
  have standard : ∀ᶠ n in atTop, ∀ w j, (ph j n w-p j n w)/(s n*g j n) = z n w j := by
    filter_upwards [S.rootCount_tendsto.eventually_gt_atTop 0] with n rn w j
    have ap := Real.sqrt_pos.mpr (dyadicLevel_pos j)
    change (_-_)/(_*_) = designFunctional (X n w) ((root j n/g j n) • (_-_))/a j
    rw [map_smul,map_sub,smul_eq_mul,rt]
    dsimp only [p,ph,X,s,a,l] at ⊢
    by_cases gg : g j n = 0
    · simp [gg]
    · field_simp [rn.ne',gg,ap.ne']; ring
  let gap := fun n w => p 1 n w-p 0 n w
  have g0 (n) : g 0 n = designFunctional m (β (S.p n*2)-β (S.p n)) := by simp [g,l,dyadicLevel,mul_comm (2:ℝ)]
  have bpos : ∀ᶠ n in atTop, 0 < g 0 n := by
    filter_upwards [ref 0,S.densities.gap_positive S.small (by norm_num : (1:ℝ)<2)] with n hn hp
    change _ = g 0 n at hn
    rw [← hn]
    simpa only [dyadicLevel,Matrix.cons_val_zero,mul_one] using hp
  have pop : Converges P.toMeasure (fun n w => gap n w/g 0 n) 1 := by
    have h := S.population_spacing_at_mean row meas B bound rank (fun n => β (S.p n*2)-β (S.p n)) (g 0)
      bpos (.of_forall fun n => (g0 n).symm) (by
        have c0 := (T 0).small.eventually S.cuts
        have c1 := (T 1).small.eventually S.cuts
        filter_upwards [c0,c1,(tendsto_nhdsWithin_iff.mp S.small).2] with n hn hn' pn x
        have ord := KernelScores.ordered_cuts (hn x) (hn' x) (by
          change S.p n*l 0 ≤ S.p n*l 1
          simpa [l,dyadicLevel] using (show S.p n ≤ S.p n*2 by linarith [show 0 < S.p n from pn]))
        have h₀ := (f 0).model n x
        have h₁ := (f 1).model n x
        change q x (S.p n*l 0) = _ at h₀
        change q x (S.p n*l 1) = _ at h₁
        change q x (S.p n*l 0) ≤ q x (S.p n*l 1) at ord
        change q x (S.p n*l 0) = designFunctional _ (β (S.p n*l 0)) at h₀
        change q x (S.p n*l 1) = designFunctional _ (β (S.p n*l 1)) at h₁
        rw [h₀,h₁] at ord
        simpa [l,dyadicLevel,map_sub] using sub_nonneg.mpr ord)
    simpa only [gap,p,l,dyadicLevel,map_sub,Matrix.cons_val_one,Matrix.cons_val_zero,mul_one] using h
  let r : Fin 3 → ℝ := ![1,t,t^2]
  have dr j : Tendsto (fun n => g j n/g 0 n) atTop (𝓝 (r j)) := by
    have lim := shifted_reference_spacing S.densities S.small (by norm_num : (1:ℝ)<2) (dyadicLevel_pos j)
    have val : (l j)^(-ξ) = r j := by
      fin_cases j <;> simp [r,t,l,dyadicLevel]
      rw [show (4:ℝ)=2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)]; ring
    rw [← val]
    apply lim.congr'
    filter_upwards [ref j,ref 0] with n hj h0
    simpa only [g,l,m,dyadicLevel,Matrix.cons_val_zero,mul_one] using congrArg₂ (· / ·) hj h0
  have ratios j : Converges P.toMeasure (fun n w => g j n/gap n w) (r j) := by
    have det : Converges P.toMeasure (fun n _ => g j n/g 0 n) (r j) := by
      intro ε he
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [Metric.tendsto_nhds.mp (dr j) ε he] with n hn
      simp [not_le.mpr hn]
    have h := map_const (pair_const det pop) (g := fun x : ℝ × ℝ => x.1/x.2) (continuous_fst.continuousAt.div continuous_snd.continuousAt one_ne_zero)
    dsimp only at h; rw [div_one] at h
    apply h.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [bpos] with n hn
    exact .of_forall fun _ => div_div_div_cancel_right₀ hn.ne' _ _
  have bias' : Converges P.toMeasure (fun n w => ((p 2 n w-p 1 n w)/gap n w-t)/s n) 0 := by
    simpa only [s,gap,div_inv_eq_mul,mul_comm] using bias
  have ss : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp S.rootCount_tendsto
  have result0 := raw_pickands_from_weak P ξ s ss sp p ph g mh z mz (G₁.map mp.aemeasurable) hw standard ratios bias'
  have my := result0.choose
  have mc := result0.choose_spec.choose
  have result := result0.choose_spec.choose_spec
  use H
  refine ⟨sym,hm,?_⟩
  use G
  refine And.intro gauss ?_
  refine ⟨?_,?_,?_⟩
  · intro n; simpa only [y,s,div_inv_eq_mul,mul_comm] using my n
  · exact mc.comp (mp.comp (continuous_blockInverse (k := 3) H c).measurable)
  · convert result using 1
    · funext n
      apply Subtype.ext; apply Measure.map_congr
      exact .of_forall fun _ => by simp only [y,s,div_inv_eq_mul,mul_comm]
    · congr 1
      apply Subtype.ext
      change G.toMeasure.map (dyadicScoreContrast H c t m) =
        ((G.toMeasure.map (blockInverse (k := 3) H c)).map (proj m)).map _
      rw [Measure.map_map mc mp,Measure.map_map (mc.comp mp) (continuous_blockInverse (k := 3) H c).measurable]
      rfl
end ExtremalQR.Curvature.IntermediateSample
