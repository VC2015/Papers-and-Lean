import ExtremalQR.WindowCount
import ExtremalQR.BasisStep
import Mathlib.Analysis.Normed.Group.Constructions
open Filter Set MeasureTheory Topology
open scoped CompactlySupported
namespace ExtremalQR.PointProcess
noncomputable section
variable {E J : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [Fintype J]

/-- Evaluation of a basis step is a function of its finitely many basis counts. -/
def stepCount {V : Type*} [AddCommMonoid V] (v : List (Set E × V)) (N : Set E → ℕ) : V :=
  (v.map fun t => N t.1 • t.2).sum

private theorem sum_step {V : Type*} [NormedAddCommGroup V] (μ : VaguePointMeasure E)
    {W : Set E} (v : List (Set E × V)) (sets : ∀ t ∈ v, MeasurableSet t.1 ∧ t.1 ⊆ W)
    {n : ℕ} (x : Fin n → E) (h : μ.measure.restrict (closure W) = ∑ i, Measure.dirac (x i)) :
    ∑ i, basisStep v (x i) = stepCount v μ.count := by
  classical
  induction v with
  | nil => simp [basisStep,stepCount]
  | cons t v ih =>
    have tail := ih (fun a ha => sets a (List.mem_cons_of_mem _ ha))
    have ht := sets t List.mem_cons_self
    simp only [basisStep,List.map_cons,List.sum_cons,Finset.sum_add_distrib,stepCount] at tail ⊢
    rw [tail,μ.count_window ht.1 (ht.2.trans subset_closure) x h,← Finset.sum_const]
    rw [Finset.sum_filter]
    apply congrArg₂ (·+·) _ rfl
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x i ∈ t.1 <;> simp [hx]

/-- Uniform approximation error times the window count controls the
error of a full finite test-integral vector, also for repeated sample atoms. -/
theorem integral_vector_step_bound (μ : VaguePointMeasure E) (f : J → E →C_c ℝ)
    (W : Set E) (hc : IsCompact (closure W)) (mw : MeasurableSet W)
    (support : ∀ j, Function.support (f j) ⊆ W)
    (v : List (Set E × (J → ℝ))) (sets : ∀ t ∈ v, MeasurableSet t.1 ∧ t.1 ⊆ W)
    (η : ℝ) (approx : ∀ x, ‖(fun j => f j x)-basisStep v x‖ ≤ W.indicator (fun _ => η) x) :
    ‖(fun j => μ.eval (f j))-stepCount v μ.count‖ ≤ η*(μ.count W:ℝ) := by
  classical
  obtain ⟨n,x,_,h⟩ := μ.onCompact (closure W) hc
  have vec : (fun j => μ.eval (f j)) = ∑ i, fun j => f j (x i) := by
    ext j
    simp only [Finset.sum_apply,VaguePointMeasure.eval]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure W)
      (fun y hy => not_ne_iff.mp fun hn => hy (subset_closure (support j hn))),h,integral_finset_sum_measure]
    · simp
    · exact fun _ _ => integrable_dirac
  rw [vec,← sum_step μ v sets x h,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => approx (x i))).trans_eq
  rw [μ.count_window mw subset_closure x h,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i ∈ W <;> simp [hx]
end
end ExtremalQR.PointProcess
