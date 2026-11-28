import ExtremalQR.WindowCount
import Mathlib.Topology.UrysohnsLemma
open Filter Set MeasureTheory Topology
open scoped CompactlySupported
namespace ExtremalQR.PointProcess.VaguePointMeasure
noncomputable section
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E]

omit [LocallyCompactSpace E] in
private theorem integral_window (μ : VaguePointMeasure E) {W : Set E} (t : E →C_c ℝ)
    (supp : Function.support t ⊆ W) {n : ℕ} (x : Fin n → E)
    (h : μ.measure.restrict (closure W) = ∑ i, Measure.dirac (x i)) : μ.eval t = ∑ i, t (x i) := by
  unfold eval
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure W) (fun y hy => not_ne_iff.mp fun hn => hy (subset_closure (supp hn))),
    h,integral_finset_sum_measure]
  · simp
  · exact fun _ _ => integrable_dirac

/-- On a relatively compact open set the count is the supremum of
continuous tests bounded above by the indicator. For each point measure
one such test attains its count, even when atoms are repeated. -/
theorem open_count_test (μ : VaguePointMeasure E) (W : Set E) (ho : IsOpen W) (hc : IsCompact (closure W)) :
    ∃ t : E →C_c ℝ, μ.eval t = (μ.count W:ℝ) ∧ ∀ ν : VaguePointMeasure E, ν.eval t ≤ (ν.count W:ℝ) := by
  classical
  obtain ⟨n,x,_,h⟩ := μ.onCompact (closure W) hc
  let s := (Finset.univ.filter (fun j => x j ∈ W)).image x
  have sub : (s:Set E) ⊆ W := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hj).2
  obtain ⟨f,one,zero,cf,bnd⟩ := exists_continuous_one_zero_of_isCompact s.finite_toSet.isCompact ho.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr sub)
  let t : E →C_c ℝ := ⟨f,cf⟩
  have supp : Function.support t ⊆ W := fun y ne => by
    by_contra no
    exact ne (zero no)
  refine ⟨t,?_,?_⟩
  · rw [integral_window μ t supp x h, count_window μ ho.measurableSet subset_closure x h,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : x j ∈ W
    · have hs : x j ∈ s := Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,rfl⟩
      simpa [hit,t] using (one hs)
    · simpa [hit,t] using (zero hit)
  · intro ν
    obtain ⟨m,y,_,h'⟩ := ν.onCompact (closure W) hc
    rw [integral_window ν t supp y h',count_window ν ho.measurableSet subset_closure y h',Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hit : y i ∈ W
    · simpa [hit,t] using (bnd (y i)).2
    · simp [hit,t,show f (y i) = 0 from zero hit]

theorem measurable_open_count (W : Set E) (ho : IsOpen W) (hc : IsCompact (closure W)) :
    Measurable (fun μ : VaguePointMeasure E => μ.count W) := by
  have lower (a : ℝ) : IsOpen {μ : VaguePointMeasure E | a < (μ.count W:ℝ)} := by
    apply isOpen_iff_mem_nhds.mpr
    intro μ hm
    obtain ⟨t,eq,le⟩ := open_count_test μ W ho hc
    have c := (continuous_apply t).comp (continuous_eval (E := E))
    apply Filter.mem_of_superset ((isOpen_lt continuous_const c).mem_nhds (x := μ) (show a < μ.eval t by rwa [eq]))
    exact fun ν h => h.trans_le (le ν)
  apply measurable_to_countable'
  intro n
  rcases n with _|n
  · have eq : (fun μ : VaguePointMeasure E => μ.count W) ⁻¹' {0} = {μ : VaguePointMeasure E | (0:ℝ) < μ.count W}ᶜ := by ext μ; simp
    rw [eq]
    exact (lower 0).measurableSet.compl
  · have eq : (fun μ : VaguePointMeasure E => μ.count W) ⁻¹' {n+1} =
        {μ : VaguePointMeasure E | (n:ℝ) < μ.count W} \ {μ : VaguePointMeasure E | ((n+1:ℕ):ℝ) < μ.count W} := by
        ext μ
        simp only [mem_preimage,mem_singleton_iff,mem_diff,mem_setOf_eq,Nat.cast_lt]
        omega
    rw [eq]
    exact (lower _).measurableSet.diff (lower _).measurableSet
end
end ExtremalQR.PointProcess.VaguePointMeasure
