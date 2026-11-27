import GenericMLGaussian.TrainingKernel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional iid sampling for a data-independent random partition.
For each realized partition the observations are relabelled by a bijection.
The partition and its training observations are then retained together, and
the same learned map is applied to every independent evaluation observation. -/
open MeasureTheory ProbabilityTheory Set
namespace GenericML.GaussianOLS
noncomputable section

variable {T U E : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace E]
variable {n m : ℕ} (P : Measure U) [IsProbabilityMeasure P]

def evaluationTuple (n : ℕ) (f : T × U → E) (p : T × (Fin n → U)) :=
  fun i => f (p.1,p.2 i)

theorem evaluationTuple_measurable (f : T × U → E) (hf : Measurable f) :
    Measurable (evaluationTuple n f) := by
  apply measurable_pi_lambda
  intro i
  exact hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

def learnedRowsKernel (n : ℕ) (f : T × U → E) : Kernel T (Fin n → E) :=
  trainingStatisticKernel (Kernel.const T (Measure.pi fun _ : Fin n => P)) (evaluationTuple n f)

theorem learnedRowsKernel_markov {f : T × U → E} (hf : Measurable f) :
    IsMarkovKernel (learnedRowsKernel P n f) :=
  trainingStatistic_markov _ (evaluationTuple_measurable f hf)

private theorem learnedRows_map {f : T × U → E} (hf : Measurable f) (t : T) :
    learnedRowsKernel P n f t =
      (Measure.pi fun _ : Fin n => P).map (fun v => evaluationTuple n f (t,v)) := by
  ext a ha
  rw [learnedRowsKernel,trainingStatisticKernel,Kernel.map_apply' _ (evaluationTuple_measurable f hf) t ha,
    Kernel.id_prod_apply' _ _ ((evaluationTuple_measurable f hf) ha),Kernel.const_apply,
    Measure.map_apply (f:=fun v => evaluationTuple n f (t,v)) ((evaluationTuple_measurable f hf).comp measurable_prodMk_left) ha]
  rfl

/-- The conditional joint distribution of the learned evaluation rows is
exactly the product of their common conditional distribution. -/
theorem learnedRowsKernel_apply {f : T × U → E} (hf : Measurable f) (t : T) :
    learnedRowsKernel P n f t = Measure.pi (fun _ : Fin n => P.map (fun u => f (t,u))) := by
  rw [learnedRows_map P hf]
  have hf' : Measurable (fun u => f (t,u)) := hf.comp measurable_prodMk_left
  haveI : IsProbabilityMeasure (P.map (fun u => f (t,u))) := Measure.isProbabilityMeasure_map hf'.aemeasurable
  exact Measure.pi_map_pi (fun _ : Fin n => hf'.aemeasurable)

/-- The kernel above is a conditional distribution in the joint-law sense. -/
theorem learnedRows_joint (ρ : Measure T) [IsProbabilityMeasure ρ] {f : T × U → E} (hf : Measurable f) :
    (ρ.prod (Measure.pi fun _ : Fin n => P)).map
      (fun p => (p.1,evaluationTuple n f p)) = ρ ⊗ₘ learnedRowsKernel P n f := by
  haveI := learnedRowsKernel_markov (n:=n) P hf
  have h := measurable_fst.prodMk (evaluationTuple_measurable (n:=n) f hf)
  ext a ha
  rw [Measure.map_apply h ha,Measure.prod_apply (h ha),Measure.compProd_apply ha]
  apply lintegral_congr
  intro t
  rw [learnedRows_map P hf,Measure.map_apply (f:=fun v => evaluationTuple n f (t,v))
    ((evaluationTuple_measurable f hf).comp measurable_prodMk_left) (measurable_prodMk_left (x:=t) ha)]
  rfl

variable {I S : Type*} [Fintype I] [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

def splitRows (e : (Fin m ⊕ Fin n) ≃ I) (v : I → U) : (Fin m → U) × (Fin n → U) :=
  (fun i => v (e (.inl i)),fun j => v (e (.inr j)))

/-- Relabelling the iid observations into disjoint training and evaluation
blocks gives their product law, for every realized partition. -/
theorem fixedSplit_preserving (e : (Fin m ⊕ Fin n) ≃ I) :
    MeasurePreserving (splitRows (U:=U) e) (Measure.pi fun _ : I => P)
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => P)) := by
  let a := MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => U) e.symm
  let b := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => U)
  have aP := measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => P) e.symm
  have bP := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => P)
  have eq : (splitRows (U:=U) e) = b ∘ a := by
    funext w
    apply Prod.ext
    · funext i
      change w (e (.inl i)) = a w (.inl i)
      simp [a,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]
    · funext j
      change w (e (.inr j)) = a w (.inr j)
      simp [a,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]
  rw [eq]
  exact bP.comp aP

def splitTrainingEvaluation (e : S → (Fin m ⊕ Fin n) ≃ I) (p : S × (I → U)) :
    (S × (Fin m → U)) × (Fin n → U) :=
  ((p.1,(splitRows (e p.1) p.2).1),(splitRows (e p.1) p.2).2)

/-- The evaluation observations remain iid and independent of the observed
partition and training rows together. The partition may have any independent
distribution on the finite or countable set of allowed splits. -/
theorem randomSplit_preserving (R : Measure S) [IsProbabilityMeasure R]
    (e : S → (Fin m ⊕ Fin n) ≃ I) :
    MeasurePreserving (splitTrainingEvaluation (U:=U) e)
      (R.prod (Measure.pi fun _ : I => P))
      ((R.prod (Measure.pi fun _ : Fin m => P)).prod (Measure.pi fun _ : Fin n => P)) := by
  have fm : Measurable (Function.uncurry (fun s => splitRows (U:=U) (e s))) :=
    measurable_from_prod_countable_right fun s => (fixedSplit_preserving P (e s)).measurable
  have skew := (MeasurePreserving.id R).skew_product fm
    (ae_of_all _ fun s => (fixedSplit_preserving P (e s)).map_eq)
  exact (measurePreserving_prodAssoc R (Measure.pi fun _ : Fin m => P)
    (Measure.pi fun _ : Fin n => P)).symm.comp skew

/-- For an independently randomized split of a full iid trial and any
measurable training rule, the learned evaluation tuple has the stated
product kernel conditional on the partition and the observed training rows. -/
theorem splitLearnedRows_joint (R : Measure S) [IsProbabilityMeasure R]
    (e : S → (Fin m ⊕ Fin n) ≃ I) {f : (S × (Fin m → U)) × U → E} (hf : Measurable f) :
    (R.prod (Measure.pi fun _ : I => P)).map
      (fun p => let q := splitTrainingEvaluation e p
                (q.1,evaluationTuple n f q)) =
      (R.prod (Measure.pi fun _ : Fin m => P)) ⊗ₘ learnedRowsKernel P n f := by
  have relabel := randomSplit_preserving P R e
  have h := measurable_fst.prodMk (evaluationTuple_measurable (n:=n) f hf)
  have joint := learnedRows_joint (n:=n) P (R.prod (Measure.pi fun _ : Fin m => P)) hf
  rw [← relabel.map_eq,Measure.map_map h relabel.measurable] at joint
  exact joint

/-- The product-law construction transports directly to observations on any
original probability space. The partition is independent of the entire
trial, while the observation coordinates are mutually independent with law P. -/
theorem independentSplitTrial_joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (part : Ω → S) (W : I → Ω → U)
    (ms : Measurable part) (mw : ∀ i, Measurable (W i))
    (ind : iIndepFun W μ) (iid : ∀ i, μ.map (W i) = P)
    (split_ind : IndepFun part (fun w i => W i w) μ)
    (e : S → (Fin m ⊕ Fin n) ≃ I) {f : (S × (Fin m → U)) × U → E} (hf : Measurable f) :
    μ.map (fun w => let q := splitTrainingEvaluation e (part w,fun i => W i w)
                    (q.1,evaluationTuple n f q)) =
      ((μ.map part).prod (Measure.pi fun _ : Fin m => P)) ⊗ₘ learnedRowsKernel P n f := by
  let R := μ.map part
  haveI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map ms.aemeasurable
  let full := fun w => (part w,fun i => W i w)
  have mt : Measurable (fun w i => W i w) := measurable_pi_lambda _ mw
  have full_m : Measurable full := ms.prodMk mt
  have allLaw : μ.map (fun w i => W i w) = Measure.pi (fun _ : I => P) := by
    rw [ind.map_fun_eq_pi_map (fun i => (mw i).aemeasurable)]
    simp only [iid]
  have pairLaw : μ.map full = R.prod (Measure.pi (fun _ : I => P)) :=
    (split_ind.map_prod_eq_prod_map_map ms.aemeasurable mt.aemeasurable).trans (by rw [allLaw])
  have split_m := (randomSplit_preserving P R e).measurable
  have learned_m := measurable_fst.prodMk (evaluationTuple_measurable (n:=n) f hf)
  have joint := splitLearnedRows_joint P R e hf
  rw [← pairLaw] at joint
  change (μ.map full).map ((fun p => (p.1,evaluationTuple n f p)) ∘ splitTrainingEvaluation e) = _ at joint
  rw [Measure.map_map (learned_m.comp split_m) full_m] at joint
  exact joint

end
end GenericML.GaussianOLS
