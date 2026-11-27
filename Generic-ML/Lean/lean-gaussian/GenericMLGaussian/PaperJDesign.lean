import GenericMLGaussian.BlockModel
import GenericMLGaussian.BlockTraining

/-! Passage from independent blocks on a regular conditional row to random
designs with a random number of blocks. On irregular designs the statistic may
be extended measurably. The marginal law is the pushforward of the joint law
of the design and its evaluation observations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace GenericML.BlockPaper
open GenericML.GaussianOLS
noncomputable section
universe u v w x y z t

/-- A sampling design and its conditional law for the evaluation records.
Only the probability of a regular design and the lower tail of the number
of blocks enter its definition. -/
structure Design (ι : Type v) (l : Filter ι) where
  H : ι → Type w
  X : ι → Type x
  [mH : ∀ i, MeasurableSpace (H i)]
  [mX : ∀ i, MeasurableSpace (X i)]
  μ : ∀ i, Measure (H i)
  [prob : ∀ i, IsProbabilityMeasure (μ i)]
  κ : ∀ i, Kernel (H i) (X i)
  [markov : ∀ i, IsMarkovKernel (κ i)]
  reg : ∀ i, Set (H i)
  mreg : ∀ i, MeasurableSet (reg i)
  regular : ∀ p > 0, ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ p
  g : ∀ i, H i → ℕ
  mg : ∀ i, Measurable (g i)
  grow : ∀ N, ∀ p > 0, ∀ᶠ i in l, (μ i).real {h | g i h < N} ≤ p

attribute [instance] Design.mH Design.mX Design.prob Design.markov

variable {d : ℕ} {c C : ℝ} {ι : Type v} {l : Filter ι}

namespace Design
variable (s : Design ι l)

/-- On regular designs the reported statistic is the specified block
statistic in conditional distribution. The real bound on the mean-score
drift may be taken to be zero throughout for an oracle standardizer. -/
def Represents {E : Type y} [MeasurableSpace E] (needsDrift : Bool)
    (bound : ∀ i, s.H i → ℝ) (T : ∀ i, s.H i × s.X i → E)
    (F : (r : Row.{u} d c C) → r.Ω → E) : Prop :=
  ∀ i h, h ∈ s.reg i → ∃ r : Row.{u} d c C, r.g = s.g i h ∧
    (needsDrift = true → r.driftSize ≤ bound i h) ∧
    ∀ A : Set E, MeasurableSet A →
      (s.κ i h).real ((fun z => T i (h,z)) ⁻¹' A) = r.P.real (F r ⁻¹' A)

/-- This lifting lemma uses a uniform finite-row estimate with the same
block-count and drift tolerances for every regular design. The joint law is
constructed from the design measure and its evaluation kernel. -/
theorem liftRegular {E : Type y} [MeasurableSpace E] {A : Type z}
    (sets : A → Set E) (msets : ∀ a, MeasurableSet (sets a))
    (ref : A → ℝ) (href : ∀ a, ref a ∈ Icc 0 1)
    (needsDrift : Bool) (bound : ∀ i, s.H i → ℝ) (mb : ∀ i, Measurable (bound i))
    (small : needsDrift = true → ∀ b > 0, ∀ p > 0,
      ∀ᶠ i in l, (s.μ i).real {h | b ≤ bound i h} ≤ p)
    (T : ∀ i, s.H i × s.X i → E) (mT : ∀ i, Measurable (T i))
    (F : (r : Row.{u} d c C) → r.Ω → E)
    (data : s.Represents needsDrift bound T F)
    (finiteRow : ∀ e > 0, ∃ N : ℕ, ∃ η > 0, ∀ r : Row.{u} d c C, N ≤ r.g →
      (needsDrift = true → r.driftSize < η) →
      ∀ a, |r.P.real (F r ⁻¹' sets a) - ref a| ≤ e)
    (e p : ℝ) (he : 0 < e) (hp : 0 < p) :
    ∀ᶠ i in l,
      (s.μ i).real {h | ∃ a, e < |(s.κ i h).real ((fun z => T i (h,z)) ⁻¹' sets a) - ref a|} ≤ p ∧
      ∀ a, |((s.μ i ⊗ₘ s.κ i).map (T i)).real (sets a) - ref a| ≤ e := by
  let D := fun i (h : s.H i) => if needsDrift then bound i h else 0
  have mD : ∀ i, Measurable (D i) := by
    cases needsDrift <;> simp [D,mb,measurable_const]
  have van : ∀ b > 0, ∀ p > 0, ∀ᶠ i in l, (s.μ i).real {h | b ≤ D i h} ≤ p := by
    intro b hb p hp
    cases needsDrift
    · filter_upwards with i
      simpa [D, not_le.mpr hb] using hp.le
    · simpa [D] using small rfl b hb p hp
  let q := fun i => trainingStatisticKernel (s.κ i) (T i)
  letI : ∀ i, IsMarkovKernel (q i) := fun i => trainingStatistic_markov _ (mT i)
  have row : ∀ r > 0, ∃ N : ℕ, ∃ η > 0, ∀ i h, h ∈ s.reg i → N ≤ s.g i h →
      D i h < η → ∀ a, |(q i h).real (sets a) - ref a| ≤ r := by
    intro e he
    obtain ⟨N,η,hη,fit⟩ := finiteRow e he
    refine ⟨N,η,hη,?_⟩
    intro i h hh many low a
    obtain ⟨r,hg,dr,rep⟩ := data i h hh
    have small' : needsDrift = true → r.driftSize < η := by
      intro yes
      exact (dr yes).trans_lt (by simpa [D,yes] using low)
    rw [show (q i h).real (sets a) =
      (s.κ i h).real ((fun z => T i (h,z)) ⁻¹' sets a) from trainingStatistic_real _ (mT i) h (msets a),
      rep _ (msets a)]
    exact fit r (hg ▸ many) small' a
  have chain := BlockTraining.randomBlockLimit s.μ q sets msets ref href s.reg s.mreg s.regular
      s.g s.mg s.grow D mD van row e p he hp
  filter_upwards [chain] with i hi
  constructor
  · apply (measureReal_mono (μ:=s.μ i) ?_).trans hi.1
    rintro h ⟨a,ha⟩
    exact ⟨a,by simpa only [q, trainingStatistic_real _ (mT i) h (msets a)] using ha⟩
  · intro a
    simpa only [q,trainingStatistic_joint _ _ (mT i)] using hi.2 a

end Design
end
end GenericML.BlockPaper
