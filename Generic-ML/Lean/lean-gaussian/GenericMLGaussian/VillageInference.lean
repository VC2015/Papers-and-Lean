import GenericMLGaussian.VillageRegular
import GenericMLGaussian.VillageCorrection
import GenericMLGaussian.PaperJDesign

/-! Proposition J.1. A row of the regular conditional law has the observed
village outcomes expressed as residuals at a coefficient whose contrast is
the causal target. Two distinct design discrepancies enter the conclusion.
One controls the centering of the contrast, the other the reported sandwich. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology
namespace GenericML.Village
open MatrixStudentization BlockPaper GaussianOLS
noncomputable section
universe u v w x

/-- The standard error of the centered village contrast is its estimated
sandwich scale divided by √G, as in `Panel.statisticUnits`. The bound is
uniform in the cutoff and includes the unconditional law of the actual
reported statistic on the joint design/evaluation space. -/
theorem paperVillageR1 {d m : ℕ} (hd : 0 < d) (a : E d) (ha : a ≠ 0) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) {ι : Type v} {l : Filter ι}
    (s : Design.{v,w,x} ι l)
    (Dmean Dcenter : ∀ i, s.H i → ℝ) (mm : ∀ i, Measurable (Dmean i))
    (mc : ∀ i, Measurable (Dcenter i))
    (smallMean : ∀ t > 0, ∀ q > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ Dmean i h} ≤ q)
    (smallCenter : ∀ t > 0, ∀ q > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ Dcenter i h} ≤ q)
    (T : ∀ i, s.H i × s.X i → ℝ) (mT : ∀ i, Measurable (T i))
    (data : ∀ i h, h ∈ s.reg i → ∃ p : Panel.{u} d m B, p.g = s.g i h ∧
       GaussianOLSMoments.lowerForm p.Q c ∧ GaussianOLSMoments.lowerForm (BlockScore.blockCov p.P p.S) c ∧
       p.avgSq ≤ Dmean i h ∧ |p.bias a| ≤ Dcenter i h ∧ ∀ z : ℝ,
        (s.κ i h).real {w | T i (h,w) < z} = p.P.real {w | p.statistic a w < z})
    (e q : ℝ) (he : 0 < e) (hq : 0 < q) :
    ∀ᶠ i in l, (s.μ i).real {h | ∃ z : ℝ, e < |(s.κ i h).real {w | T i (h,w) < z} - normalCDF z|} ≤ q ∧
      ∀ z : ℝ, |(s.μ i ⊗ₘ s.κ i).real {hw | T i hw < z} - normalCDF z| ≤ e := by
  let D := fun i h => max (Dmean i h) (Dcenter i h)
  have md : ∀ i, Measurable (D i) := fun i => (mm i).max (mc i)
  have small : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ D i h} ≤ p := by
    intro t ht p hp
    filter_upwards [smallMean t ht (p/2) (half_pos hp), smallCenter t ht (p/2) (half_pos hp)] with i hm hc
    have incl : {h | t ≤ D i h} ⊆ {h | t ≤ Dmean i h} ∪ {h | t ≤ Dcenter i h} :=
      fun v h => Or.elim (le_max_iff.mp (show t ≤ max (Dmean i v) (Dcenter i v) from h)) Or.inl Or.inr
    exact (measureReal_mono (μ:=s.μ i) incl).trans ((measureReal_union_le _ _).trans
      ((add_le_add hm hc).trans_eq (add_halves p)))
  let K := fun i => trainingStatisticKernel (s.κ i) (T i)
  letI : ∀ i, IsMarkovKernel (K i) := fun i => trainingStatistic_markov _ (mT i)
  have rows : ∀ e > 0, ∃ N : ℕ, ∃ η > 0, ∀ i h, h ∈ s.reg i → N ≤ s.g i h → D i h < η →
       ∀ z : ℝ, |(K i h).real (Iio z)-normalCDF z| ≤ e := by
    intro tol htol
    obtain ⟨N,η,hη,good⟩ := regularVillage.{u} (m:=m) hd a ha hc hB tol htol
    refine ⟨N,η,hη,?_⟩
    intro i h reg big low z
    obtain ⟨p,hg,lQ,lJ,rm,ct,rep⟩ := data i h reg
    rw [show (K i h).real (Iio z) = (s.κ i h).real {w | T i (h,w) < z} from
      trainingStatistic_real _ (mT i) h measurableSet_Iio,rep z]
    exact good p lQ lJ (hg ▸ big) ((max_le_max rm ct).trans_lt low) z
  have limit := BlockTraining.randomBlockLimit s.μ K Iio (fun _ => measurableSet_Iio)
    normalCDF (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) s.reg s.mreg s.regular s.g s.mg s.grow D md small rows e q he hq
  filter_upwards [limit] with i hi
  constructor
  · apply (measureReal_mono (μ:=s.μ i) ?_).trans hi.1
    rintro h ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [show (K i h).real (Iio z) = (s.κ i h).real {w | T i (h,w) < z} from
      trainingStatistic_real _ (mT i) h measurableSet_Iio]
    exact hz
  · intro z
    have id : (K i ∘ₘ s.μ i).real (Iio z) = (s.μ i ⊗ₘ s.κ i).real {w | T i w < z} := by
      rw [show K i ∘ₘ s.μ i = (s.μ i ⊗ₘ s.κ i).map (T i) from trainingStatistic_joint _ _ (mT i)]
      simp only [Measure.real,Measure.map_apply (mT i) measurableSet_Iio]
      rfl
    rw [← id]
    exact hi.2 z

/-- Multiplying the reported village sandwich by a degrees-of-freedom factor
which tends to one under the joint law preserves (R1). The factor can also
depend on the held-out observations. -/
theorem paperVillageCorrectedR1 {d m : ℕ} (hd : 0 < d) (a : E d) (ha : a ≠ 0) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) {ι : Type v} {l : Filter ι}
    (s : Design.{v,w,x} ι l)
    (Dmean Dcenter : ∀ i, s.H i → ℝ) (mm : ∀ i, Measurable (Dmean i))
    (mc : ∀ i, Measurable (Dcenter i))
    (smallMean : ∀ t > 0, ∀ q > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ Dmean i h} ≤ q)
    (smallCenter : ∀ t > 0, ∀ q > 0, ∀ᶠ i in l, (s.μ i).real {h | t ≤ Dcenter i h} ≤ q)
    (T : ∀ i, s.H i × s.X i → ℝ) (mT : ∀ i, Measurable (T i))
    (data : ∀ i h, h ∈ s.reg i → ∃ p : Panel.{u} d m B, p.g = s.g i h ∧
       GaussianOLSMoments.lowerForm p.Q c ∧ GaussianOLSMoments.lowerForm (BlockScore.blockCov p.P p.S) c ∧
       p.avgSq ≤ Dmean i h ∧ |p.bias a| ≤ Dcenter i h ∧ ∀ z : ℝ,
        (s.κ i h).real {w | T i (h,w) < z} = p.P.real {w | p.statistic a w < z})
    (k : ∀ i, s.H i × s.X i → ℝ)
    (factor : ∀ t > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i ⊗ₘ s.κ i).real {w | t < |k i w - 1|} ≤ p) :
    ∀ e > 0, ∀ᶠ i in l, ∀ z, |(s.μ i ⊗ₘ s.κ i).real {w | T i w / Real.sqrt (k i w) < z} - normalCDF z| ≤ e := by
  apply correctedSandwichR1 (fun i => s.μ i ⊗ₘ s.κ i) T k mT _ factor
  intro e he
  filter_upwards [paperVillageR1 hd a ha hc hB s Dmean Dcenter mm mc smallMean smallCenter T mT data
    e 1 he zero_lt_one] with i result
  exact result.2

end
end GenericML.Village
