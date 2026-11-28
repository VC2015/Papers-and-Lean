import ExtremalQR.Meyer
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A finite grid records which cells are empty. The void probability of every
union of cells determines the law of that record. This is the first step from
the scalar Meyer limit to the joint marked point process in Theorem 4.1. -/
open Filter MeasureTheory Set
open scoped Topology
namespace ExtremalQR.PointProcess

variable {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

private def pattern (A : ι → Set Ω) (s t : Finset ι) :=
  {w | (∀ i ∈ s, w ∈ A i) ∧ (∀ i ∈ t, w ∉ A i)}

private theorem measurable_pattern (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (s t : Finset ι) : MeasurableSet (pattern A s t) := by
  classical
  have he : pattern A s t = (⋂ i ∈ s, A i) ∩ (⋂ i ∈ t, (A i)ᶜ) := by
    ext w
    simp [pattern]
  rw [he]
  exact (MeasurableSet.biInter s.countable_toSet fun i _ => hm i).inter
    (MeasurableSet.biInter t.countable_toSet fun i _ => (hm i).compl)

private theorem split_pattern [DecidableEq ι] (P : Measure Ω) [IsFiniteMeasure P]
    (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (s t : Finset ι) (i : ι) : P.real (pattern A s (insert i t)) =
      P.real (pattern A s t) - P.real (pattern A (insert i s) t) := by
  have he : pattern A s (insert i t) = pattern A s t \ pattern A (insert i s) t := by
    ext w
    simp only [pattern, mem_setOf_eq, mem_diff, Finset.forall_mem_insert]
    tauto
  rw [he, measureReal_diff _ (measurable_pattern _ hm _ _)]
  exact fun w h => ⟨fun j hj => h.1 j (Finset.mem_insert_of_mem hj), h.2⟩

/-- Convergence of finite intersections of void events gives the probability
of every specified combination of empty and occupied cells. -/
theorem void_pattern_limit (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : ℕ → ι → Set Ω) (B : ι → Set Ω') (ma : ∀ n i, MeasurableSet (A n i))
    (mb : ∀ i, MeasurableSet (B i))
    (void : ∀ s : Finset ι, Tendsto (fun n => P.real {w | ∀ i ∈ s, w ∈ A n i}) atTop
      (𝓝 (Q.real {w | ∀ i ∈ s, w ∈ B i}))) (s t : Finset ι) :
    Tendsto (fun n => P.real {w | (∀ i ∈ s, w ∈ A n i) ∧ (∀ i ∈ t, w ∉ A n i)}) atTop
      (𝓝 (Q.real {w | (∀ i ∈ s, w ∈ B i) ∧ (∀ i ∈ t, w ∉ B i)})) := by
  classical
  change Tendsto (fun n => P.real (pattern (A n) s t)) _ (𝓝 (Q.real (pattern B s t)))
  induction t using Finset.induction_on generalizing s with
  | empty => simpa [pattern] using void s
  | insert i t hi ih =>
    simp only [split_pattern P _ (ma _) _ _ _, split_pattern Q _ mb _ _ _]
    exact (ih s).sub (ih (insert i s))

/-- The random subset of indices whose cells are empty. -/
noncomputable def voidSet [Fintype ι] (A : ι → Set Ω) (w : Ω) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => w ∈ A i

omit [MeasurableSpace Ω] in
private theorem voidSet_eq_pattern [Fintype ι] [DecidableEq ι] (A : ι → Set Ω) (s : Finset ι) :
    {w | voidSet A w = s} = pattern A s (Finset.univ \ s) := by
  classical
  ext w
  change (Finset.univ.filter (fun i => w ∈ A i) = s) ↔ _
  simp only [pattern, mem_setOf_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ h => h, fun _ h => h⟩
  · rintro ⟨hy, hn⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Classical.byContradiction fun h' => hn i h' h, hy i⟩

private theorem integral_grid [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    (A : ι → Set Ω) (mA : ∀ i, MeasurableSet (A i)) (f : Finset ι → ℝ) :
    (∫ w, f (voidSet A w) ∂P) = ∑ s : Finset ι, P.real {w | voidSet A w = s} * f s := by
  classical
  let E := fun s : Finset ι => {w | voidSet A w = s}
  have hm (s) : MeasurableSet (E s) := by
    change MeasurableSet {w | voidSet A w = s}
    rw [voidSet_eq_pattern]
    exact measurable_pattern A mA _ _
  have he (w) : f (voidSet A w) = ∑ s : Finset ι, (E s).indicator (fun _ => f s) w := by
    simp [E,Set.indicator_apply,eq_comm (a := voidSet A w)]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (hm i))]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const (f i) (hm i)

/-- The entire occupancy grid has a limiting law. Any function of the finitely
many occupied cells may be tested, including a vector of coarser counts. -/
theorem void_grid_limit [Fintype ι] (P : Measure Ω) (Q : Measure Ω')
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : ℕ → ι → Set Ω) (B : ι → Set Ω') (ma : ∀ n i, MeasurableSet (A n i))
    (mb : ∀ i, MeasurableSet (B i))
    (void : ∀ s : Finset ι, Tendsto (fun n => P.real {w | ∀ i ∈ s, w ∈ A n i}) atTop
      (𝓝 (Q.real {w | ∀ i ∈ s, w ∈ B i}))) (f : Finset ι → ℝ) :
    Tendsto (fun n => ∫ w, f (voidSet (A n) w) ∂P) atTop (𝓝 (∫ w, f (voidSet B w) ∂Q)) := by
  classical
  simp only [integral_grid P _ (ma _) f, integral_grid Q _ mb f, voidSet_eq_pattern]
  exact tendsto_finset_sum _ fun s _ =>
    (void_pattern_limit P Q A B ma mb void s (Finset.univ \ s)).mul_const _

end ExtremalQR.PointProcess
