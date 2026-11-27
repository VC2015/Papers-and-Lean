import GenericMLGaussian.PaperD1Training
import GenericMLGaussian.SplitEvaluation

/-! The statistic in Lemma D.1 under an independently drawn partition.
The evaluation input of the theorem is obtained by applying the same
measurable learner to each member of the evaluation block. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace GenericML.GaussianOLS
open GaussianOLSMoments
noncomputable section
local instance paperD1SplitConvex {d : ℕ} : Convexity.ConvexSpace ℝ (EuclideanSpace ℝ (Fin d)) :=
  Convexity.ConvexSpace.ofModule

/-- The unconditional statistic law in the kernel statement is the law of
the observed statistic calculated after randomly partitioning the full iid
sample and transforming each evaluation row using its training sample. -/
theorem splitStatisticLaw {S U E V I : Type*} [Fintype I] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] [MeasurableSpace U] [MeasurableSpace E] [MeasurableSpace V]
    {m n : ℕ} (P : Measure U) [IsProbabilityMeasure P] (R : Measure S) [IsProbabilityMeasure R]
    (split : S → (Fin m ⊕ Fin n) ≃ I) {f : (S × (Fin m → U)) × U → E} (mf : Measurable f)
    {T : (S × (Fin m → U)) × (Fin n → E) → V} (mT : Measurable T) :
    trainingStatisticKernel (learnedRowsKernel P n f) T ∘ₘ
      (R.prod (Measure.pi fun _ : Fin m => P)) =
    (R.prod (Measure.pi fun _ : I => P)).map (fun p =>
      let q := splitTrainingEvaluation split p
      T (q.1,evaluationTuple n f q)) := by
  let g := fun p : S × (I → U) => let q := splitTrainingEvaluation split p
                                  (q.1,evaluationTuple n f q)
  have mg : Measurable g := (measurable_fst.prodMk (evaluationTuple_measurable (n:=n) f mf)).comp
    (randomSplit_preserving P R split).measurable
  letI := learnedRowsKernel_markov (n:=n) P mf
  rw [trainingStatistic_joint _ _ mT,← splitLearnedRows_joint P R split mf]
  exact Measure.map_map mT mg

/-- The same identity on the original trial probability space, using
independence of its observed partition from the full iid observation vector. -/
theorem independentTrialStatisticLaw {S U E V I Ω : Type*} [Fintype I] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] [MeasurableSpace U] [MeasurableSpace E]
    [MeasurableSpace V] [MeasurableSpace Ω] {m n : ℕ} (P : Measure U) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (part : Ω → S) (W : I → Ω → U)
    (ms : Measurable part) (mw : ∀ i, Measurable (W i)) (ind : iIndepFun W μ)
    (iid : ∀ i, μ.map (W i) = P) (indpart : IndepFun part (fun w i => W i w) μ)
    (split : S → (Fin m ⊕ Fin n) ≃ I) {f : (S × (Fin m → U)) × U → E} (mf : Measurable f)
    {T : (S × (Fin m → U)) × (Fin n → E) → V} (mT : Measurable T) :
    trainingStatisticKernel (learnedRowsKernel P n f) T ∘ₘ
      ((μ.map part).prod (Measure.pi fun _ : Fin m => P)) =
    μ.map (fun w => let q := splitTrainingEvaluation split (part w,fun i => W i w)
                    T (q.1,evaluationTuple n f q)) := by
  letI := learnedRowsKernel_markov (n:=n) P mf
  letI : IsProbabilityMeasure (μ.map part) := μ.isProbabilityMeasure_map ms.aemeasurable
  let g := fun w => let q := splitTrainingEvaluation split (part w,fun i => W i w)
                    (q.1,evaluationTuple n f q)
  have mg : Measurable g := (measurable_fst.prodMk (evaluationTuple_measurable (n:=n) f mf)).comp
    ((randomSplit_preserving P (μ.map part) split).measurable.comp (ms.prodMk (measurable_pi_lambda _ mw)))
  rw [trainingStatistic_joint _ _ mT,← independentSplitTrial_joint P μ part W ms mw ind iid indpart split mf]
  exact Measure.map_map mT mg

section Learned
variable {d : ℕ} {δ c C : ℝ} {ι U : Type*} {l : Filter ι} {Ω : ι → Type*}
    [MeasurableSpace U] [∀ i, MeasurableSpace (Ω i)]
    (n : ι → ℕ) (hn : Tendsto n l atTop) (P : ι → Measure U) [∀ i, IsProbabilityMeasure (P i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, Ω i × U → Obs d) (mf : ∀ i, Measurable (f i))
    (reg : ∀ i, Set (Ω i)) (hreg : ∀ i, MeasurableSet (reg i))
    (rare : ∀ p : ℝ, 0<p → ∀ᶠ i in l, (μ i).real (reg i)ᶜ ≤ p)
include hn mf hreg rare

theorem paperD1LearnedGaussian (hδ : 0<δ) (hc : 0<c) (hC : 0≤C) (b : Bool)
    (T : ∀ i, Ω i × rowSample d (n i) → EuclideanSpace ℝ (Fin d))
    (mT : ∀ i, Measurable (T i))
    (data : ∀ i t, t ∈ reg i → ∃ r : RegularLaw d δ c C, (P i).map (fun v => f i (t,v)) = r.law ∧
      ∀ w ∉ singularSample, T i (t,w) = coefficientStatistic b r.law (fun j x => x j) w)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    let κ := fun i => learnedRowsKernel (P i) (n i) (f i)
    ∀ᶠ i in l,
      (μ i).real {t | ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧
        Convexity.IsConvexSet ℝ A ∧ e < |(κ i t).real ((fun w => T i (t,w)) ⁻¹' A) -
          (stdGaussian _).real A|} ≤ p ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → Convexity.IsConvexSet ℝ A →
        |((trainingStatisticKernel (κ i) (T i)) ∘ₘ μ i).real A-(stdGaussian _).real A| ≤ e := by
  intro κ
  letI : ∀ i, IsMarkovKernel (κ i) := fun i => learnedRowsKernel_markov _ (mf i)
  refine paperD1Gaussian n hn μ κ reg hreg rare hδ hc hC b T mT ?_ e p he hp
  intro i t ht
  obtain ⟨r,law,agree⟩ := data i t ht
  refine ⟨r,?_,agree⟩
  change learnedRowsKernel (P i) (n i) (f i) t = _
  rw [learnedRowsKernel_apply (P i) (mf i) t,law]
  rfl

theorem paperD1LearnedCovariance (hδ : 0<δ) (hc : 0<c)
    (T : ∀ i, Ω i × rowSample d (n i) → ℝ) (mT : ∀ i, Measurable (T i))
    (data : ∀ i t, t ∈ reg i → ∃ r : RegularLaw d δ c C, (P i).map (fun v => f i (t,v)) = r.law ∧
      ∀ w ∉ singularSample, T i (t,w) = relativeError r.law w)
    (threshold e p : ℝ) (hthr : 0<threshold) (he : 0<e) (hp : 0<p) :
    let κ := fun i => learnedRowsKernel (P i) (n i) (f i)
    ∀ᶠ i in l,
      (μ i).real {t | e < (κ i t).real {w | threshold ≤ T i (t,w)}} ≤ p ∧
      ((trainingStatisticKernel (κ i) (T i)) ∘ₘ μ i).real (Ici threshold) ≤ e := by
  intro κ
  letI : ∀ i, IsMarkovKernel (κ i) := fun i => learnedRowsKernel_markov _ (mf i)
  refine paperD1Covariance (C:=C) n hn μ κ reg hreg rare hδ hc T mT ?_ threshold e p hthr he hp
  intro i t ht
  obtain ⟨r,law,agree⟩ := data i t ht
  refine ⟨r,?_,agree⟩
  change learnedRowsKernel (P i) (n i) (f i) t = _
  rw [learnedRowsKernel_apply (P i) (mf i) t,law]
  rfl
end Learned
end
end GenericML.GaussianOLS
