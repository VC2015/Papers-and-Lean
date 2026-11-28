import ExtremalQR.BernoulliTransform
import ExtremalQR.IntermediateScore

/-! # Characteristic function of the intermediate-order intercept score -/

open Filter Set MeasureTheory ProbabilityTheory Complex
open scoped Topology BigOperators
namespace ExtremalQR.ScoreLaw

/-- Under i.i.d. sampling, rare events of probability `p n` give the
intercept-only intermediate score in Lemma 9.6(i). Its characteristic
function tends to that of the standard normal law at every real argument. -/
theorem iid_score_charFun {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure S) [IsProbabilityMeasure ν]
    (T : ℕ → ℕ) (p : ℕ → ℝ) (X : ∀ n, Fin (T n) → Ω → S)
    (hm : ∀ n i, Measurable (X n i)) (ind : ∀ n, iIndepFun (X n) P)
    (hlaw : ∀ n i, P.map (X n i) = ν) (A : ℕ → Set S) (hA : ∀ n, MeasurableSet (A n))
    (prob : ∀ n, ν.real (A n) = p n) (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n)
    (hp' : ∀ n, p n ≤ 1) (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n * (T n : ℝ)) atTop atTop) (t : ℝ) :
    let score := fun n ω =>
      (∑ i, ((A n).indicator (fun _ => (1 : ℝ)) (X n i ω) - p n)) /
        Real.sqrt (p n * (T n : ℝ))
    Tendsto (fun n => charFun (P.map (score n)) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  intro score
  apply (IntermediateScore.bernoulli_score_transform_gaussian T p hT hp hp' hsmall hcount t).congr
  intro n
  let u := t / Real.sqrt (p n * (T n : ℝ))
  have sm : Measurable (score n) := by
    dsimp [score]
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_const.indicator (hA n)).comp (hm n i)).sub measurable_const)
  have mexp : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * x * I)) := by fun_prop
  rw [charFun_apply_real, integral_map sm.aemeasurable mexp.aestronglyMeasurable]
  have h := BernoulliTransform.bernoulli_transform P ν (X n) (hm n) (ind n)
    (hlaw n) (A n) (hA n) (p n) u (prob n)
  rw [show IntermediateScore.factor (p n) u =
      (1 - p n : ℂ) * cexp ((u * -p n : ℝ) * I) +
      (p n : ℂ) * cexp ((u * (1 - p n) : ℝ) * I) by
        simp only [IntermediateScore.factor, ofReal_sub, ofReal_one]; rw [mul_comm u, mul_comm u]]
    at *
  rw [← h]
  apply integral_congr_ae (Eventually.of_forall (fun ω => ?_))
  congr 2
  push_cast
  dsimp [score, u]
  push_cast
  rw [← Finset.mul_sum]
  ring

end ExtremalQR.ScoreLaw
