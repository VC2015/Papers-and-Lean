import GenericML.LearningTheorem
import GenericML.LearningRankApplication

open MeasureTheory Finset GenericML.Population
namespace GenericML.Learning.Causal
noncomputable section

/-- A centered causal predictor represented by a dictionary with d columns has
expected effect excess at most 32 M² d/n, where M bounds all transformed
responses and predictions. -/
theorem finiteDictionaryLearner {Z X B S J:Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Fintype J] {μ:Measure X} {ν:Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {K:ℝ} (T:Trial X Z μ ν K)
    (Db:Dictionary Z B K) (Ds:Dictionary Z S K)
    (m:Method) {n:ℕ} (hn:0<n) (star:B×S) (fit:Sample n X→B×S)
    (best:∀ f,(regression T Db Ds m).risk μ star ≤ (regression T Db Ds m).risk μ f)
    (emp:∀ s f,(∑ i,(regression T Db Ds m).loss (s i) (fit s)) ≤
        ∑ i,(regression T Db Ds m).loss (s i) f)
    (regular:(regression T Db Ds m).Regular μ n star fit)
    (mmse:AEStronglyMeasurable (fun s=>∫ z,(Ds.val z (fit s).2-Ds.val z star.2)^2 ∂ν) (iid n μ))
    (meffect:AEStronglyMeasurable (fun s=>effectRisk T Ds (fit s).2-effectRisk T Ds star.2) (iid n μ))
    (cols:J→X→ℝ) (coeff:(B×S)→J→ℝ)
    (repr:∀ x f,(regression T Db Ds m).pred x f-(regression T Db Ds m).pred x star =
      ∑ j, coeff f j*cols j x) :
    (∫ s,effectRisk T Ds (fit s).2-effectRisk T Ds star.2 ∂iid n μ) ≤
      32*(2*K^2)^2*(Fintype.card J:ℝ)/(n:ℝ) := by
  letI : Nonempty (B×S) := ⟨star⟩
  let r := regression T Db Ds m
  let h := fun x f=>r.pred x f-r.pred x star
  let M := 2*K^2
  have hM : 0<M := mul_pos (by norm_num) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one T.hK))
  have hL : 0<8*M := by positivity
  have base := (causalLearner T Db Ds m hn star fit best emp regular mmse meffect).2.2
  have rank := offsetRankBound μ hn h (8*M)⁻¹ (inv_pos.mpr hL)
    (columnSubspace cols coeff h repr) (r.integrableOffset μ hn hM star fit regular)
  apply base.trans ((mul_le_mul_of_nonneg_left rank (show 0≤16*M by positivity)).trans ?_)
  change (16*M)*((Fintype.card J:ℝ)/(4*(8*M)⁻¹*n)) ≤ _
  apply le_of_eq
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  change _ = 32*M^2*(Fintype.card J:ℝ)/n
  field_simp [hM.ne',hn'.ne']
  ring

end
end GenericML.Learning.Causal
