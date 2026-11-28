import ExtremalQR.DyadicRegression
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
private abbrev V (d : ℕ) := Fin d → ℝ
/-- Theorem 6.1(v), equation (6.2), including the continuous variance at
zero tail index. The three fitted quantiles use their common sample mean. -/
theorem theorem_6_1_v {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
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
    let y : ℕ → Ω → ℝ := fun n w => S.rootCount n*(rawPickands (fun j => ph j n w)-ξ)
    ∃ H : V d ≃ₗ[ℝ] (V d →ₗ[ℝ] ℝ), (∀ u v, H u v = H v u) ∧ (∀ v, H v v = ∫ x, (∑ i, row x i*v i)^2/(K x)^ξ ∂μ) ∧
      let π := pickandsDesignFactor H (fun j => ∫ x, row x j ∂μ) (fun i j => ∫ x, row x i*row x j ∂μ)
      let σ := if ξ = 0 then 3*π/(4*(Real.log 2)^4)
        else π*(ξ^2*(2^((2:ℝ)*ξ+1)+1))/(2*((2:ℝ)^ξ-1)*Real.log 2)^2
      let target : ProbabilityMeasure ℝ := ⟨gaussianReal 0 σ.toNNReal,inferInstance⟩
      ∃ my : ∀ n, Measurable (y n), Tendsto (fun n => P.map (my n).aemeasurable) atTop (𝓝 target) := by
  intro p ph t bias y
  obtain ⟨H,sym,hm,G,law,my,mc,weak⟩ := S.dyadic_regression_weak row meas mK B bound rank mq β f ref bias
  refine ⟨H,sym,hm,my,?_⟩
  have ident := dyadic_contrast_gaussian H (fun j => ∫ x, row x j ∂μ) (fun i j => ∫ x, row x i*row x j ∂μ) G ξ law
  convert weak using 1
  congr 1
  apply Subtype.ext
  exact ident.symm
end ExtremalQR.Curvature.IntermediateSample
