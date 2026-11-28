import ExtremalQR.RegressionLimit
import ExtremalQR.DesignHessian

/-! For independent and stationary data, (5.4) follows from the conditional quantile-density
assumptions and the nonsingular second moment of the design. The reference
quantile spacing is identified with the mean-design spacing in (5.2). -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology
namespace ExtremalQR.Curvature.IntermediateSample

variable {mode : IntermediateSamplingMode}
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Q : ℝ → ℝ} {q : X → ℝ → ℝ} {K : X → ℝ} {ξ : ℝ}
variable {P : ProbabilityMeasure Ω} {μ : Measure X} {κ : Kernel X ℝ}
variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]
variable {d : ℕ}
private abbrev V (d : ℕ) := Fin d → ℝ

omit [IsMarkovKernel κ] in
theorem exists_design_hessian (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bounded : ∀ j x, |row x j| ≤ B j)
    (rank : ∀ z : V d, z ≠ 0 → 0 < ∫ x, (∑ i, row x i*z i)^2 ∂μ)
    : ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ u v, H u v = H v u) ∧
      (∃ h > 0, ∀ t : V d, h*‖t‖^2 ≤ H t t) ∧
      ∀ t, H t t = ∫ x, (∑ i, row x i*t i)^2/(K x)^ξ ∂μ := by
  obtain ⟨lo,hi,hlo,hK⟩ := S.compactK
  have e : Nonempty X := ⟨(ae_of_all μ (fun _ : X => True.intro)).exists.choose⟩
  let x0 := Classical.choice e
  let w := fun a : ℝ => (a^ξ)⁻¹
  have hw : ContinuousOn w (Icc lo hi) := fun a ha =>
    ((Real.continuousAt_rpow_const a ξ (Or.inl (hlo.trans_le ha.1).ne')).inv₀
      (Real.rpow_pos_of_pos (hlo.trans_le ha.1) ξ).ne').continuousWithinAt
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨K x0,hK x0⟩ hw
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨K x0,hK x0⟩ hw
  obtain ⟨H,hs,hc,hM⟩ := ExtremalQR.DesignHessian.exists_hessian μ row meas B bounded
    (fun x => w (K x)) ((mK.pow_const ξ).inv) (inv_pos.mpr (Real.rpow_pos_of_pos (hlo.trans_le ha.1) ξ))
    (fun x => ⟨hmin (hK x),hmax (hK x)⟩) rank
  have Hm (t) : H t t = ∫ x, (∑ i, row x i*t i)^2/(K x)^ξ ∂μ := by
    simpa [w,div_eq_mul_inv] using hM t
  exact ⟨H,hs,hc,Hm⟩

/-- The single-level regression theorem. Its Gaussian covariance is
specified by the design second moment and the pushforward by
`-Q_H⁻¹ / curvature m ξ`. Both the invertibility of `Q_H` and the weak limit
are conclusions. The equality of the two population spacings records the
paper's choice of the reference design. -/
theorem iid_intermediate_regression (S : IntermediateSample P.toMeasure μ κ Q q K ξ mode)
    (row : X → V d) (meas : ∀ i, Measurable (fun x => row x i)) (mK : Measurable K)
    (B : Fin d → NNReal) (bounded : ∀ j x, |row x j| ≤ B j)
    (rank : ∀ z : V d, z ≠ 0 → 0 < ∫ x, (∑ i, row x i*z i)^2 ∂μ)
    (β : ℝ → V d) (hβ : ∀ n x, q x (S.p n) = designFunctional (row x) (β (S.p n)))
    (fit : ℕ → Ω → V d) (mfit : ∀ n, Measurable (fit n))
    (minim : ∀ n w t, ∑ i, Extreme.checkLoss (S.p n)
        ((S.Z n i w).2 - designFunctional (row (S.Z n i w).1) (fit n w)) ≤
      ∑ i, Extreme.checkLoss (S.p n) ((S.Z n i w).2 - designFunctional (row (S.Z n i w).1) t))
    {m : ℝ} (hm : 1 < m) (ref : V d)
    (spacing : ∀ᶠ n in atTop, Q (m*S.p n)-Q (S.p n) =
      designFunctional ref (β (m*S.p n)-β (S.p n))) :
    let c := ExtremalQR.Intermediate.curvature m ξ
    let z := fun n w => (Real.sqrt (S.p n*S.T n) / designFunctional ref (β (m*S.p n)-β (S.p n))) •
      (fit n w-β (S.p n))
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ t, H t t = ∫ x, (∑ i, row x i*t i)^2 / (K x)^ξ ∂μ) ∧
      (∀ u v, H u v = H v u) ∧ ∃ G : ProbabilityMeasure (V d),
      (∀ t : V d, (∫ v : V d, Complex.exp ((↑(∑ j, v j*t j):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*(∫ x, row x i*row x j ∂μ)):ℂ)/2)) ∧
      ∃ mz : ∀ n, Measurable (z n), Tendsto (fun n => P.map (mz n).aemeasurable) atTop
        (𝓝 (G.map (inverseScore H c).continuous_of_finiteDimensional.measurable.aemeasurable)) := by
  intro c z
  obtain ⟨H,hs,hc,Hm⟩ := S.exists_design_hessian row meas mK B bounded rank
  obtain ⟨G,hG,mt,_,ht⟩ := S.iid_regression_weak row meas B bounded (fun n => β (S.p n)) hβ fit mfit
    minim hm H hs hc (fun t => by simpa only [designFunctional_apply] using Hm t)
  have mz n : Measurable (z n) := by
    exact ((mfit n).sub (measurable_const (a := β (S.p n)))).const_smul (Real.sqrt (S.p n*S.T n) / designFunctional ref (β (m*S.p n)-β (S.p n)))
  refine ⟨H,Hm,hs,G,hG,mz,ht.congr' ?_⟩
  filter_upwards [spacing] with n hn
  apply Subtype.ext
  apply Measure.map_congr
  exact ae_of_all _ fun _ => by simp [z,scale,rootCount,hn]

end ExtremalQR.Curvature.IntermediateSample
