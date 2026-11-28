import ExtremalQR.ResponsePointChart
open Filter Set MeasureTheory Topology
open scoped Topology ENNReal NNReal CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {D Ω : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [CompactSpace D]
variable {shape : ℝ → ℝ}

/-- Finite empirical point measure in the coordinate h of Lemma 9.5;
the upper endpoint at infinity is outside the state space. -/
def empiricalPointMeasure (C : ResponsePointChart shape) (n : ℕ) (z : ℕ → ℝ × D) :
    VaguePointMeasure (ℝ≥0 × D) :=
  pointOfAtoms {i | i < n ∧ C.h (z i).1 ≠ ∞} (fun i => ((C.h (z i).1).toNNReal,(z i).2))
    (fun _ _ => (finite_Iio n).subset fun _ h => h.1.1)

theorem empiricalPointMeasure_measurable [MeasurableSpace Ω] [Nonempty D] [SecondCountableTopology D]
    (C : ResponsePointChart shape) (n : ℕ) (Z : ℕ → Ω → ℝ × D) (mz : ∀ i, Measurable (Z i)) :
    Measurable (fun w => empiricalPointMeasure C n (fun i => Z i w)) := by
  apply measurable_pointOfAtoms
  · intro i
    exact (MeasurableSet.const _).inter (((C.continuous.measurable.comp (mz i).fst) (measurableSet_singleton ∞)).compl)
  · exact fun i => (ENNReal.measurable_toNNReal.comp (C.continuous.measurable.comp (mz i).fst)).prodMk (mz i).snd

theorem empiricalPointMeasure_eval (C : ResponsePointChart shape) (n : ℕ) (z : ℕ → ℝ × D)
    (f : (ℝ≥0 × D) →C_c ℝ) :
    (empiricalPointMeasure C n z).eval f = ∑ i ∈ Finset.range n,
      if C.h (z i).1 = ∞ then 0 else f ((C.h (z i).1).toNNReal,(z i).2) := by
  classical
  unfold empiricalPointMeasure
  rw [pointOfAtoms_eval,tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases top : C.h (z i).1 = ∞ <;> simp [Set.indicator_apply,top,Finset.mem_range.mp hi]
  · intro i hi
    simp [Set.indicator_apply,show ¬ i < n from fun h => hi (Finset.mem_range.mpr h)]

theorem arrivalPointMeasure_eval_vector {ι : Type*} [Fintype ι] (K : D → ℝ) (pK : ∀ x, 0 < K x)
    (H : ℝ) (bound : ∀ x, K x ≤ H) (z : ℕ → ℝ × D)
    (grow : Tendsto (fun i => markedArrivalTime z (i+1)) atTop atTop)
    (f : ι → (ℝ≥0 × D) →C_c ℝ) :
    (fun j => (arrivalPointMeasure K pK H bound z).eval (f j)) =
      ∑' i, (fun j => f j (arrivalLocation K z i)) := by
  classical
  let C := ⋃ j, tsupport (f j)
  have hc : IsCompact C := isCompact_iUnion fun j => (f j).hasCompactSupport
  have labs : arrivalLabels z = univ := eq_univ_of_forall (fun _ => grow)
  have fin := arrival_locally_finite K pK H bound z C hc
  have sum : Summable (fun i j => f j (arrivalLocation K z i)) := by
    apply summable_of_finite_support
    apply fin.subset
    intro i hi
    refine ⟨grow,?_⟩
    by_contra no
    apply hi
    funext j
    exact not_ne_iff.mp fun ne => no (mem_iUnion.mpr ⟨j,subset_tsupport (f j) ne⟩)
  funext j
  rw [tsum_apply sum]
  exact (pointOfAtoms_eval (arrivalLabels z) (arrivalLocation K z) (arrival_locally_finite K pK H bound z) (f j)).trans
    (by simp [labs])
end
end ExtremalQR.PointProcess
