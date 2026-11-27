import GenericMLGaussian.VillageObservedDesign
import GenericMLGaussian.VillageInference

/-! The village-month result for a supplied array of observed weighted
responses and regressors. Both the estimate and its sandwich standard error
in the conclusion are computed from those observations. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace GenericML.Village.ObservedStudy
open BlockPaper
noncomputable section
universe u v w
variable {ι : Type u} {l : Filter ι} {s : Design.{u,v,w} ι l} {d m : ℕ} {c B : ℝ} {a : E d}
    (S : ObservedStudy s d m c B a)

def Dmean (i : ι) (h : s.H i) := (S.data i h).avgSq (s.κ i h)
def Dcenter (i : ι) (h : s.H i) := |(S.data i h).bias (s.κ i h) a|
def statistic (i : ι) (w : s.H i × s.X i) := (S.data i w.1).statistic a w.2

/-- The reported contrast obeys (R1) under the month-level moment and
eigenvalue assumptions and the two conditional-mean discrepancy limits. -/
theorem paperVillageObservedR1 (ha : a ≠ 0) (hc : 0<c) (hB : 0≤B)
    (mm : ∀ i, Measurable (S.Dmean i)) (mc : ∀ i, Measurable (S.Dcenter i))
    (smallMean : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ S.Dmean i h} ≤ p)
    (smallCenter : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ S.Dcenter i h} ≤ p)
    (mT : ∀ i, Measurable (S.statistic i)) (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | ∃ z : ℝ, e < |(s.κ i h).real {w | S.statistic i (h,w) < z} - normalCDF z|} ≤ p ∧
      ∀ z : ℝ, |(s.μ i ⊗ₘ s.κ i).real {w | S.statistic i w < z} - normalCDF z| ≤ e := by
  have hd : 0<d := by
    by_contra! h
    obtain rfl : d=0 := Nat.eq_zero_of_le_zero h
    apply ha
    ext i
    exact Fin.elim0 i
  apply paperVillageR1.{w} (m:=m) hd a ha hc hB s S.Dmean S.Dcenter mm mc
    smallMean smallCenter S.statistic mT _ e p he hp
  intro i h good
  let W := S.data i h
  let reg := S.regular i h good
  obtain ⟨lQ,lV,mean,bias,stat⟩ := W.identify reg hc hB
  refine ⟨W.panel reg,rfl,lQ,lV,mean.le,(congrArg abs bias).le,?_⟩
  intro z
  change (s.κ i h).real {w | W.statistic a w < z} = _
  simp_rw [stat]
  rfl

/-- A random degrees-of-freedom factor multiplying the village sandwich
preserves marginal (R1) whenever it converges to one under the joint law. -/
theorem paperVillageObservedCorrectedR1 (ha : a ≠ 0) (hc : 0<c) (hB : 0≤B)
    (mm : ∀ i, Measurable (S.Dmean i)) (mc : ∀ i, Measurable (S.Dcenter i))
    (smallMean : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ S.Dmean i h} ≤ p)
    (smallCenter : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ S.Dcenter i h} ≤ p)
    (mT : ∀ i, Measurable (S.statistic i)) (k : ∀ i, s.H i × s.X i → ℝ)
    (factor : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i ⊗ₘ s.κ i).real {w | t < |k i w-1|} ≤ p) :
    ∀ e > 0, ∀ᶠ i in l, ∀ z, |(s.μ i ⊗ₘ s.κ i).real
      {w | S.statistic i w / Real.sqrt (k i w) < z} - normalCDF z| ≤ e := by
  apply correctedSandwichR1 (fun i => s.μ i ⊗ₘ s.κ i) S.statistic k mT _ factor
  intro e he
  filter_upwards [S.paperVillageObservedR1 ha hc hB mm mc smallMean smallCenter mT
    e 1 he zero_lt_one] with i hi
  exact hi.2

end
end GenericML.Village.ObservedStudy
