import ExtremalQR.OpenCountWitness
open Filter Set MeasureTheory Topology
open scoped ENNReal
namespace ExtremalQR.PointProcess.VaguePointMeasure
noncomputable section
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]

/-- The integer count on sets with compact closure. -/
def count (μ : VaguePointMeasure E) (A : Set E) := ⌊μ.measure.real A⌋₊

/-- A simple point measure has an injective listing of its atoms on each
compact set. Empirical point measures can have multiplicities. -/
def Simple (μ : VaguePointMeasure E) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ (n : ℕ) (x : Fin n → E), Function.Injective x ∧
    (∀ i, x i ∈ K) ∧ μ.measure.restrict K = ∑ i, Measure.dirac (x i)

omit [BorelSpace E] [T2Space E] in
private theorem measure_window (μ : VaguePointMeasure E) {K A : Set E} (mA : MeasurableSet A)
    (sub : A ⊆ K) {n : ℕ} (x : Fin n → E) (h : μ.measure.restrict K = ∑ i, Measure.dirac (x i)) :
    (μ.measure A) = ∑ i, A.indicator (fun _ => (1:ℝ≥0∞)) (x i) := by
  rw [← inter_eq_self_of_subset_left sub,← Measure.restrict_apply mA,h,Measure.finset_sum_apply]
  simp [Measure.dirac_apply' _ mA,inter_eq_self_of_subset_left sub]
  rfl

theorem count_window (μ : VaguePointMeasure E) {K A : Set E} (mA : MeasurableSet A)
    (sub : A ⊆ K) {n : ℕ} (x : Fin n → E) (h : μ.measure.restrict K = ∑ i, Measure.dirac (x i))
    [DecidablePred (fun i => x i ∈ A)] :
    μ.count A = (Finset.univ.filter (fun i => x i ∈ A)).card := by
  classical
  have meas : μ.measure A = ((Finset.univ.filter (fun i => x i ∈ A)).card : ℝ≥0∞) := by
    rw [measure_window μ mA sub x h,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x i ∈ A <;> simp [hx]
  simp [count,measureReal_def,meas]

theorem packing_bound (μ : VaguePointMeasure E) {O : Set E} (co : IsCompact (closure O))
    (mo : MeasurableSet O) {D : Set (Set E)} (meas : ∀ i ∈ D, MeasurableSet i)
    (pack : OpenPacking D O) : ∑ i ∈ pack.cells, μ.count i.1 ≤ μ.count O := by
  classical
  obtain ⟨n,x,_,h⟩ := μ.onCompact (closure O) co
  rw [count_window μ mo subset_closure x h,Finset.card_filter]
  calc
    _ = ∑ i ∈ pack.cells, ∑ j, (if x j ∈ i.1 then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [count_window μ (meas i.1 i.2) ((pack.inside i hi).trans subset_closure) x h,Finset.card_filter]
    _ = _ := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.card_filter]
      by_cases mem : x j ∈ O
      · simp only [mem,if_true]
        apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha,hit⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb,hit'⟩ := Finset.mem_filter.mp hb
        by_contra ne
        exact Set.disjoint_left.mp (pack.separate ha hb ne) hit hit'
      · simp only [mem,if_false,Nat.le_zero,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
        intro i hi hit
        exact mem (pack.inside i hi hit)

theorem simple_window_points (μ : VaguePointMeasure E) (simple : μ.Simple) {O : Set E}
    (co : IsCompact (closure O)) (mo : MeasurableSet O) :
    ∃ S : Finset E, (S : Set E) ⊆ O ∧ S.card = μ.count O ∧
      ∀ A : Set E, MeasurableSet A → A ⊆ O → ∀ a ∈ S, a ∈ A → μ.count A ≠ 0 := by
  classical
  obtain ⟨n,x,inj,_,h⟩ := simple (closure O) co
  let s := Finset.univ.filter (fun j => x j ∈ O)
  refine ⟨s.image x,?_,?_,?_⟩
  · rintro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hj).2
  · rw [Finset.card_image_of_injective _ inj,count_window μ mo subset_closure x h]
  · intro A mA sub a ha hit
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    rw [count_window μ mA (sub.trans subset_closure) x h]
    exact Finset.card_ne_zero.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
end
end ExtremalQR.PointProcess.VaguePointMeasure
