import GenericML.LearningAggregation
import GenericML.LearningColumns

open MeasureTheory Finset GenericML.Population
namespace GenericML.Learning.Causal
noncomputable section

/-- Conditioning on the sample that trained the initial k candidates makes
the two lists of predictions fixed. Empirical minimization over separate
simplexes has conditional expected excess effect risk at most 64 M² k/n. -/
theorem simplexAggregation {Z X:Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ:Measure X} {ν:Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K:ℝ} (T:Trial X Z μ ν K) (m:Method) {k n:ℕ} (hn:0<n)
    (bc sc:Fin k→Z→ℝ) (mb:∀ i,Measurable (bc i)) (ms:∀ i,Measurable (sc i))
    (hb:∀ i z,|bc i z|≤K) (hs:∀ i z,|sc i z|≤K)
    (star:stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k))
    (fit:Sample n X→stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin k)) :
    let Db:=simplexDictionary bc mb hb
    let Ds:=simplexDictionary sc ms hs
    let r:=regression T Db Ds m
    (∀ f,r.risk μ star ≤ r.risk μ f) →
    (∀ s f,(∑ i,r.loss (s i) (fit s)) ≤ ∑ i,r.loss (s i) f) →
    r.Regular μ n star fit →
    AEStronglyMeasurable (fun s=>∫ z,(Ds.val z (fit s).2-Ds.val z star.2)^2 ∂ν) (iid n μ) →
    AEStronglyMeasurable (fun s=>effectRisk T Ds (fit s).2-effectRisk T Ds star.2) (iid n μ) →
    (∫ s,effectRisk T Ds (fit s).2-effectRisk T Ds star.2 ∂iid n μ) ≤
      64*(2*K^2)^2*(k:ℝ)/(n:ℝ) := by
  intro Db Ds r best emp regular imse ieffect
  obtain ⟨cols,coeff,repr⟩ := simplexCenteredColumns T m bc sc mb ms hb hs star
  have h := finiteDictionaryLearner T Db Ds m hn star fit best emp regular imse ieffect cols coeff repr
  convert h using 1
  simp [Fintype.card_sum]
  ring

end
end GenericML.Learning.Causal
