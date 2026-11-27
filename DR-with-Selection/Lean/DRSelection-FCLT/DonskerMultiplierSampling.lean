import DonskerMultiplierComparison
import SampleSymmetrization
import Mathlib.Data.Fin.Tuple.Sort

/-! Permuting the iid rows by frozen multiplier ranks preserves the law of
each prefix. Hence only the ordinary empirical-process prefix moments enter
the multiplier comparison. Measurable majorants allow the row norm itself
to be nonmeasurable. -/

open MeasureTheory ProbabilityTheory Finset Set
open scoped BigOperators
noncomputable section
namespace DRSelection.DonskerMultiplier

variable {S O V E : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The data in the prefix of a fixed rank order. -/
noncomputable def prefixRows {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) (W : ℕ → O → S)
    (o : O) (j : Fin (k.val+1)) : S :=
  W (σ (j.castLE (Nat.succ_le_of_lt k.isLt))).val o

theorem prefix_preserves {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (μ : Measure O) (P : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (hw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i)=P) :
    MeasurePreserving (prefixRows σ k W) μ (Measure.pi (fun _ : Fin (k.val+1) => P)) := by
  let t (j : Fin (k.val+1)) := (σ (j.castLE (Nat.succ_le_of_lt k.isLt))).val
  have inj : Function.Injective t := fun i j h => Fin.ext (congrArg (fun z : Fin n => z.val) (σ.injective (Fin.ext h)))
  have mm (j : Fin (k.val+1)) : Measurable (fun o => W (t j) o) := hw _
  refine ⟨measurable_pi_lambda _ mm,?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mm i).aemeasurable)).mp (iid.precomp inj)
  simpa only [law] using h

/-- Measurable ordinary-prefix upper bound for a single family of weight
drops after freezing the multiplier order. -/
noncomputable def prefixMajorant {n : ℕ} (σ : Equiv.Perm (Fin n)) (W : ℕ → O → S) (a : ℕ → ℝ)
    (M : (k : ℕ) → (Fin k → S) → ℝ) (o : O) : ℝ :=
  ∑ k : Fin n, (a k - a (k.val+1)) * M (k.val+1) (prefixRows σ k W o)

/-- At fixed ranks, the expected majorant is exactly a weighted sum of the
unweighted iid prefix expectations. -/
theorem prefixMajorant_integral {n : ℕ} (σ : Equiv.Perm (Fin n))
    (μ : Measure O) (P : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (W : ℕ → O → S) (hw : ∀ i, Measurable (W i)) (iid : iIndepFun W μ)
    (law : ∀ i, μ.map (W i)=P) (a : ℕ → ℝ) (M : (k : ℕ) → (Fin k → S) → ℝ)
    (mM : ∀ k, Measurable (M k)) (iM : ∀ k, Integrable (M k) (Measure.pi (fun _ : Fin k => P))) :
    Integrable (prefixMajorant σ W a M) μ ∧
      (∫ o, prefixMajorant σ W a M o ∂μ) =
        ∑ k : Fin n, (a k - a (k.val+1)) * ∫ x, M (k.val+1) x ∂(Measure.pi (fun _ : Fin (k.val+1) => P)) := by
  have hp k := prefix_preserves σ k μ P W hw iid law
  have it (k : Fin n) : Integrable (fun o => (a k - a (k.val+1)) * M (k.val+1) (prefixRows σ k W o)) μ :=
    (((hp k).integrable_comp (mM _).aestronglyMeasurable).mpr (iM _)).const_mul _
  refine ⟨integrable_finset_sum _ (fun k _ => it k), ?_⟩
  unfold prefixMajorant
  rw [integral_finset_sum _ (fun k _ => it k)]
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul,← (hp k).map_eq,integral_map (hp k).measurable.aemeasurable (mM _).aestronglyMeasurable]

omit [MeasurableSpace S] [MeasurableSpace O] [NormedSpace ℝ E] in
/-- A majorant at the actual rank prefixes suffices for this observation. -/
theorem prefixMajorant_dominates_at {n : ℕ} (σ : Equiv.Perm (Fin n)) (W : ℕ → O → S)
    (x : S → E) (a : ℕ → ℝ) (dec : ∀ i<n, a (i+1) ≤ a i)
    (M : (k : ℕ) → (Fin k → S) → ℝ) (o : O) (bound : ∀ k : Fin n, ‖∑ j, x (prefixRows σ k W o j)‖ ≤ M (k.val+1) (prefixRows σ k W o)) :
    (∑ i ∈ range n, (a i-a (i+1)) * ‖∑ j ∈ range (i+1), orderedRows σ (fun k => x (W k.val o)) j‖) ≤
        prefixMajorant σ W a M o := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (dec _ k.isLt))
  have eq : ∑ j ∈ range (k.val+1), orderedRows σ (fun i => x (W i.val o)) j =
      ∑ j, x (prefixRows σ k W o j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [orderedRows,prefixRows,dif_pos (i.isLt.trans_le (Nat.succ_le_of_lt k.isLt))]
    rfl
  rw [eq]
  exact bound _

omit [MeasurableSpace S] [MeasurableSpace O] [NormedSpace ℝ E] in
/-- The iid majorant dominates each norm in the ordered prefix inequality. -/
theorem prefixMajorant_dominates {n : ℕ} (σ : Equiv.Perm (Fin n)) (W : ℕ → O → S)
    (x : S → E) (a : ℕ → ℝ) (dec : ∀ i<n, a (i+1) ≤ a i)
    (M : (k : ℕ) → (Fin k → S) → ℝ) (bound : ∀ k z, ‖∑ j, x (z j)‖ ≤ M k z) (o : O) :
    (∑ i ∈ range n, (a i-a (i+1)) * ‖∑ j ∈ range (i+1), orderedRows σ (fun k => x (W k.val o)) j‖) ≤
        prefixMajorant σ W a M o := by

  exact prefixMajorant_dominates_at σ W x a dec M o (fun k => bound _ _)

/-- The event specifying a sorting permutation is measurable, including
ties, which are broken deterministically by index. -/
theorem measurable_sort_fiber {n : ℕ} (w : Fin n → V → ℝ) (hw : ∀ i, Measurable (w i))
    (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {v | Tuple.sort (fun i => w i v) = σ} := by
  have eq : {v | Tuple.sort (fun i => w i v) = σ} =
     ⋂ i : Fin n, ⋂ j : Fin n,
       {v | (i≤j → w (σ i) v ≤ w (σ j) v) ∧
         (i<j → w (σ i) v = w (σ j) v → σ i < σ j)} := by
    ext v
    simp only [mem_setOf_eq,mem_iInter]
    rw [eq_comm,Tuple.eq_sort_iff]
    exact ⟨fun ⟨h,g⟩ i j => ⟨fun hij => h hij,g i j⟩,fun h => ⟨fun {i j} hij => (h i j).1 hij,fun i j => (h i j).2⟩⟩
  rw [eq]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i≤j <;> by_cases h' : i<j <;> by_cases h'' : σ i < σ j <;>
    simp only [h,h',h'',true_implies,false_implies,imp_false,implies_true,true_and,and_true] <;> first
    | exact (measurableSet_le (hw _) (hw _)).inter ((measurableSet_eq_fun (hw _) (hw _)).compl)
    | exact measurableSet_le (hw _) (hw _)
    | exact (measurableSet_eq_fun (hw _) (hw _)).compl
    | exact MeasurableSet.univ

end DRSelection.DonskerMultiplier
