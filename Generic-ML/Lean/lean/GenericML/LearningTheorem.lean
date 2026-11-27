import GenericML.LearningCausal
import GenericML.LearningRegularity

open MeasureTheory Finset GenericML.Population
namespace GenericML.Learning.Causal
noncomputable section

/-- Theorem 5.2 for the two randomized-trial transformations. The offset
expectation includes fresh observations and Rademacher signs; the two errors
on the left include a fresh covariate draw and the random training sample. -/
theorem causalLearner {Z X B S:Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ:Measure X} {ν:Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K:ℝ}
    (T:Trial X Z μ ν K) (Db:Dictionary Z B K) (Ds:Dictionary Z S K)
    (m:Method) {n:ℕ} (hn:0<n) (star:B×S) (fit:Sample n X→B×S)
    (best:∀ f,(regression T Db Ds m).risk μ star ≤ (regression T Db Ds m).risk μ f)
    (emp:∀ s f,(∑ i,(regression T Db Ds m).loss (s i) (fit s)) ≤
        ∑ i,(regression T Db Ds m).loss (s i) f)
    (regular:(regression T Db Ds m).Regular μ n star fit)
    (mmse:AEStronglyMeasurable (fun s=>∫ z,(Ds.val z (fit s).2-Ds.val z star.2)^2 ∂ν) (iid n μ))
    (meffect:AEStronglyMeasurable (fun s=>effectRisk T Ds (fit s).2-effectRisk T Ds star.2) (iid n μ)) :
    0 ≤ (∫ s,∫ z,(Ds.val z (fit s).2-Ds.val z star.2)^2 ∂ν ∂iid n μ) ∧
    (∫ s,∫ z,(Ds.val z (fit s).2-Ds.val z star.2)^2 ∂ν ∂iid n μ) ≤
      (∫ s,effectRisk T Ds (fit s).2-effectRisk T Ds star.2 ∂iid n μ) ∧
    (∫ s,effectRisk T Ds (fit s).2-effectRisk T Ds star.2 ∂iid n μ) ≤
      (16*(2*K^2))*offsetComplexity μ n
        (fun x f=>(regression T Db Ds m).pred x f-(regression T Db Ds m).pred x star)
        (8*(2*K^2))⁻¹ := by
  haveI : Nonempty (B×S) := ⟨star⟩
  let r := regression T Db Ds m
  have hM : 0 < r.M := by
    change 0 < 2*K^2
    exact mul_pos (by norm_num) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one T.hK))
  have h := r.nearOracle μ hn hM star fit best emp regular
  have transferFit (s:Sample n X) := transfer T Db Ds m star (fit s) best
  have nonneg (s:Sample n X) : 0 ≤ ∫ z,(Ds.val z (fit s).2-Ds.val z star.2)^2 ∂ν :=
    integral_nonneg (fun _=>sq_nonneg _)
  have ieffect := regular.gap.mono' meffect (ae_of_all _ (fun s=>by
    rw [Real.norm_eq_abs,abs_of_nonneg ((nonneg s).trans (transferFit s).1)]
    exact (transferFit s).2))
  have imse := ieffect.mono' mmse (ae_of_all _ (fun s=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg s)]
    exact (transferFit s).1))
  refine ⟨integral_nonneg (fun _=>integral_nonneg (fun _=>sq_nonneg _)),?_,?_⟩
  · exact integral_mono imse ieffect (fun s=>(transfer T Db Ds m star (fit s) best).1)
  · exact (integral_mono ieffect regular.gap (fun s=>(transfer T Db Ds m star (fit s) best).2)).trans h

end
end GenericML.Learning.Causal
