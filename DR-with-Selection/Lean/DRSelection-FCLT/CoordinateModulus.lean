import CondBLTransfer
open MeasureTheory Set Filter Finset
open scoped Topology
noncomputable section
namespace DRSelection.JointBootstrap

/-- A simultaneous modulus for a finite vector follows from coordinate
moduli, even when all coordinates use the same multiplier draw. -/
theorem finite_outer_tail {O : Type*} [MeasurableSpace O] {V : ℕ → Type*}
    [∀ n, MeasurableSpace (V n)] (μ : Measure O) [IsProbabilityMeasure μ]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (k : ℕ) (E : ∀ n, O → Fin k → Set (V n)) (A : ∀ n, O → Set (V n))
    (sub : ∀ n o, A n o ⊆ ⋃ c, E n o c) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ c, Tendsto (fun n => μ.real {o | κ/(k+1) < (Q n).real (E n o c)}) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {o | κ < (Q n).real (A n o)}) atTop (𝓝 0) := by
  have hsum : (∑ _c : Fin k, κ/((k:ℝ)+1)) ≤ κ := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  apply squeeze_zero (fun n => measureReal_nonneg) _ (by simpa using tendsto_finset_sum univ (fun c _ => h c))
  intro n
  refine le_trans (b := μ.real (⋃ c, {o | κ/(k+1) < (Q n).real (E n o c)}))
    (measureReal_mono ?_) (measureReal_iUnion_fintype_le _)
  intro o ho
  by_contra hbad
  simp only [mem_iUnion,mem_setOf_eq,not_exists,not_lt] at hbad
  exact (not_lt_of_ge ((measureReal_mono (μ := Q n) (sub n o)).trans
    ((measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun c _ => hbad c).trans hsum)))) ho

end DRSelection.JointBootstrap
