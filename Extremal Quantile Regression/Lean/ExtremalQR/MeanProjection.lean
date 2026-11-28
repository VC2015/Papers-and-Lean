import ExtremalQR.PickandsWeak
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
namespace ExtremalQR.Curvature.IntermediateSample
open ExtremalQR.Spacings
private abbrev V (d : ℕ) := Fin d → ℝ

theorem sample_mean_converges {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X} {κ : Kernel X ℝ}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] {Q q K ξ mode}
    (S : IntermediateSample P μ κ Q q K ξ mode) {d : ℕ} (row : X → V d)
    (meas : ∀ j, Measurable (fun x => row x j)) (B : Fin d → NNReal) (bound : ∀ j x, |row x j| ≤ B j) :
    Converges P (S.meanRow row) (fun j => ∫ x, row x j ∂μ) := by
  apply jointly_close
  intro j r hr
  let m := ∫ x, row x j ∂μ
  have intg : Integrable (fun x => row x j) μ :=
    (integrable_const (B j:ℝ)).mono' (meas j).aestronglyMeasurable (.of_forall (bound j))
  have W := S.design_weak_law (fun _ x => row x j-m) (fun _ => (meas j).sub_const _)
    (B := (B j:ℝ)+|m|) (.of_forall fun _ x => (abs_sub _ _).trans (add_le_add_right (bound j x) _))
    (.of_forall fun _ => by simp [integral_sub intg (integrable_const m),m])
  apply (W r hr).congr'
  filter_upwards [S.sample_size_tendsto.eventually_gt_atTop 0] with n hn
  apply congrArg P
  ext w
  simp only [Set.mem_setOf_eq,meanRow,Real.dist_eq,sub_zero,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hn.ne',m]

/-- A sample-mean projection of a tight vector of normalized coefficients
has the weak law obtained by evaluating its limit at the population mean. -/
theorem project_weak_at_mean {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    (P : ProbabilityMeasure Ω) (Z : ℕ → Ω → Fin k → V d) (mZ : ∀ n, Measurable (Z n))
    (G : ProbabilityMeasure (Fin k → V d)) (weak : Tendsto (fun n => P.map (mZ n).aemeasurable) atTop (𝓝 G))
    (X : ℕ → Ω → V d) (mX : ∀ n, Measurable (X n)) (μ : V d) (mean : Converges P.toMeasure X μ)
    (a : Fin k → ℝ) :
    let L := fun (x : V d) (z : Fin k → V d) (j : Fin k) => designFunctional x (z j)/a j
    ∃ (m : ∀ n, Measurable (fun w => L (X n w) (Z n w))) (ml : Measurable (L μ)),
      Tendsto (fun n => P.map (m n).aemeasurable) atTop (𝓝 (G.map ml.aemeasurable)) := by
  intro L
  have cont : Continuous (fun z : V d × (Fin k → V d) => L z.1 z.2) := by
    simp only [L,designFunctional_apply]; fun_prop
  have fix : Continuous (L μ) := cont.comp (continuous_const.prodMk continuous_id)
  have ml n := cont.measurable.comp ((mX n).prodMk (mZ n))
  have lf n := fix.measurable.comp (mZ n)
  have lim : Tendsto (fun n => P.map (lf n).aemeasurable) atTop (𝓝 (G.map fix.measurable.aemeasurable)) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ G weak fix).congr
    intro n; apply Subtype.ext; exact Measure.map_map fix.measurable (mZ n)
  refine ⟨ml,fix.measurable,StochasticArgmin.weak_of_close P _ _ ml lf _ lim ?_⟩
  let R := fun n w => dist (L (X n w) (Z n w)) (L μ (Z n w))
  have rem := sequential_remainder P.toMeasure Z X μ R (StochasticArgmin.tight_of_weak P Z mZ G weak) mean (by
    intro j hj w v zv xv
    have h := (cont.continuousAt.tendsto.comp (xv.prodMk_nhds zv)).dist (fix.continuousAt.tendsto.comp zv)
    simpa only [dist_self] using h)
  intro ε he
  simpa only [R,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using rem ε he
end ExtremalQR.Curvature.IntermediateSample
