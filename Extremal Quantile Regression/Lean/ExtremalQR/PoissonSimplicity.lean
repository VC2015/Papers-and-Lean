import ExtremalQR.DiffusePartition
import ExtremalQR.CountCollisions
open Filter Set MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped Topology ENNReal NNReal
namespace ExtremalQR.PointProcess
noncomputable section
private theorem poisson_double_bound (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | 1 < n} ≤ (r:ℝ)^2/2 := by
  classical
  let V := ({0} : Set ℕ)ᶜ
  let A := {n : ℕ | 1 < n}
  have mv : MeasurableSet V := (measurableSet_singleton 0).compl
  have ma : MeasurableSet A := Set.to_countable A |>.measurableSet
  have pt (n : ℕ) : A.indicator (fun _ => (1:ℝ)) n ≤ n - V.indicator (fun _ => (1:ℝ)) n := by
    rcases n with _|n
    · simp [V,A]
    · cases n with
      | zero => simp [V,A]
      | succ k => simp [V,A,Set.indicator_apply]
  have h := integral_mono (μ := poissonMeasure r) ((integrable_const (1:ℝ)).indicator ma)
    ((poisson_integrable_count r).sub ((integrable_const (1:ℝ)).indicator mv)) pt
  simp only [Pi.sub_apply] at h
  rw [integral_sub (poisson_integrable_count r) ((integrable_const (1:ℝ)).indicator mv),
    integral_indicator_const _ ma, integral_indicator_const _ mv,poisson_mean_count] at h
  have h0 : (poissonMeasure r).real {0} = Real.exp (-(r:ℝ)) := by
    rw [Measure.real,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    change (ENNReal.ofReal (poissonPMFReal r 0)).toReal = _
    simp [poissonPMFReal,Real.exp_nonneg]
  simpa [V,measureReal_compl (measurableSet_singleton (0:ℕ)),h0] using
    h.trans (by simpa [V,measureReal_compl (measurableSet_singleton (0:ℕ)),h0] using poisson_cell_loss r.coe_nonneg)

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]

private theorem count_mono_window (μ : VaguePointMeasure E) {K A C : Set E} (hc : IsCompact K)
    (ma : MeasurableSet A) (mc : MeasurableSet C) (sub : A ⊆ C) (inc : C ⊆ K) :
    μ.count A ≤ μ.count C := by
  classical
  obtain ⟨n,x,_,h⟩ := μ.onCompact K hc
  rw [μ.count_window ma (sub.trans inc) x h,μ.count_window mc inc x h]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub (Finset.mem_filter.mp hi).2⟩

theorem simple_of_singletons (μ : VaguePointMeasure E) (single : ∀ x : E, μ.count {x} ≤ 1) : μ.Simple := by
  classical
  intro K compact
  obtain ⟨n,x,ins,h⟩ := μ.onCompact K compact
  refine ⟨n,x,?_,ins,h⟩
  intro a b eq
  have s := single (x a)
  rw [μ.count_window (measurableSet_singleton _) (singleton_subset_iff.mpr (ins a)) x h] at s
  apply Finset.card_le_one.mp s a (by simp) b (by simp [eq])

/-- A point measure with Poisson counts and diffuse Radon intensity is
almost surely simple. The proof permits arbitrary mark distributions. -/
theorem diffuse_poisson_simple {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    [SigmaCompactSpace E] (Y : Ω → VaguePointMeasure E) (m : Measure E) [NoAtoms m] [m.OuterRegular]
    [IsFiniteMeasureOnCompacts m]
    (law : ∀ C : Set E, MeasurableSet C → IsCompact (closure C) →
      MeasurePreserving (fun w => (Y w).count C) Q (poissonMeasure (m C).toNNReal)) :
    ∀ᵐ w ∂Q, (Y w).Simple := by
  classical
  have loc (K : Set E) (hc : IsCompact K) : ∀ᵐ w ∂Q, ∀ x ∈ K, (Y w).count {x} ≤ 1 := by
    let bad := {w | ¬ ∀ x ∈ K, (Y w).count {x} ≤ 1}
    suffices Q.real bad = 0 by
      exact (ae_iff.mpr ((measureReal_eq_zero_iff (μ := Q)).mp this))
    apply le_antisymm _ measureReal_nonneg
    apply le_of_forall_pos_le_add
    intro ε he
    let δ := ε/(1+m.real K)
    have hδ : 0 < δ := div_pos he (by positivity)
    obtain ⟨n,C,p,_,cover,total⟩ := diffuse_compact_partition m K hc δ hδ
    let A := fun i : Fin n => {w | 1 < (Y w).count (C i)}
    have sub : bad ⊆ ⋃ i, A i := by
      intro w hw
      change ¬ ∀ x ∈ K, (Y w).count {x} ≤ 1 at hw
      push_neg at hw
      obtain ⟨x,hx,hit⟩ := (show ∃ x ∈ K, 1 < (Y w).count {x} by simpa [bad] using hw)
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover.symm ▸ hx : x ∈ ⋃ i, C i)
      exact mem_iUnion.mpr ⟨i,hit.trans_le (count_mono_window _ hc (measurableSet_singleton _) (p i).1
        (singleton_subset_iff.mpr hi) (p i).2.1)⟩
    have bd (i) : Q.real (A i) ≤ δ*m.real (C i) := by
      have cc := hc.of_isClosed_subset isClosed_closure (closure_minimal (p i).2.1 hc.isClosed)
      have eq := (law (C i) (p i).1 cc).measure_preimage (s := {n : ℕ | 1 < n}) ((Set.to_countable _).measurableSet.nullMeasurableSet)
      have b := poisson_double_bound (m (C i)).toNNReal
      have q : Q.real (A i) ≤ (m.real (C i))^2/2 := (congrArg ENNReal.toReal eq).le.trans b
      exact q.trans (by nlinarith [mul_le_mul_of_nonneg_right (p i).2.2 (measureReal_nonneg (μ := m) (s := C i)),sq_nonneg (m.real (C i))])
    have h := (measureReal_mono (μ := Q) sub).trans
      ((measureReal_iUnion_fintype_le A).trans (Finset.sum_le_sum fun i _ => bd i))
    rw [← Finset.mul_sum,total] at h
    have id : δ*(1+m.real K) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [ae_all_iff.mpr fun n => loc (compactCovering E n) (isCompact_compactCovering E n)] with w hw
  apply simple_of_singletons
  intro x
  obtain ⟨n,h⟩ := exists_mem_compactCovering x
  exact hw n x h
end
end ExtremalQR.PointProcess
