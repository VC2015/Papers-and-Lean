import EmpiricalEntropy
import Mathlib.Analysis.SpecificLimits.Normed

/-! A probability bound for a pathwise dyadic approximation. The exceptional
event is controlled by the countable union of finite collections of edges,
so the index set of the process may be uncountable. -/
open Set MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace DRSelection.FCLT.Chaining
variable {Ω T : Type*} [MeasurableSpace Ω]

theorem real_countable_union_bound (Q : Measure Ω) [IsFiniteMeasure Q]
    (A : ℕ → Set Ω) (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (summ : Summable p)
    (bound : ∀ k, Q.real (A k) ≤ p k) :
    Q.real (⋃ k, A k) ≤ ∑' k, p k := by
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp
  rw [ofReal_measureReal, ENNReal.ofReal_tsum_of_nonneg hp summ]
  apply (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum _)
  intro k
  rw [← ofReal_measureReal (μ:=Q) (s:=A k)]
  exact ENNReal.ofReal_le_ofReal (bound k)

private theorem chain_path (v : ℕ → ℝ) (x : ℝ) (rate : ℕ → ℝ)
    (hr : ∀ k, 0 ≤ rate k) (hs : Summable rate) (lim : Tendsto v atTop (𝓝 x))
    (edges : ∀ k, |v (k+1)-v k| ≤ rate k) :
    |x - v 0| ≤ ∑' k, rate k := by
  have stepSum (n : ℕ) : |v n-v 0| ≤ ∑ k ∈ range n, rate k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      calc
        _ ≤ |v (n+1)-v n|+|v n-v 0| := abs_sub_le _ _ _
        _ ≤ _ := by linarith only [edges n,ih]
  apply le_of_tendsto ((lim.sub_const _).abs)
  exact Filter.Eventually.of_forall fun k => (stepSum k).trans (hs.sum_le_tsum _ (fun j _ => hr j))

/-- For each radius compare a realized pair of consecutive grid points.
Charging only realized pairs avoids demanding a small variance for
distant points that are never adjacent in the approximation. -/
theorem countable_chain (Q : Measure Ω) [IsFiniteMeasure Q]
    (G : ℕ → Type*) [∀ k, Fintype (G k)] (π : (k : ℕ) → T → G k)
    (V : (k : ℕ) → G k → Ω → ℝ) (X : T → Ω → ℝ)
    (rate p : ℕ → ℝ) (hr : ∀ k, 0 ≤ rate k) (hs : Summable rate)
    (hp : ∀ k, 0 ≤ p k) (hps : Summable p)
    (lim : ∀ t ω, Tendsto (fun k => V k (π k t) ω) atTop (𝓝 (X t ω)))
    (tail : ∀ k t, Q.real {ω | rate k < |V (k+1) (π (k+1) t) ω - V k (π k t) ω|} ≤
      p k / Fintype.card (G k × G (k+1))) :
    Q.real {ω | ∃ t, (∑' k, rate k) < |X t ω - V 0 (π 0 t) ω|} ≤ ∑' k, p k := by
  classical
  let bad (k : ℕ) (j : G k × G (k+1)) : Set Ω := if ∃ t, (π k t,π (k+1) t) = j then
    {ω | rate k < |V (k+1) j.2 ω - V k j.1 ω|} else ∅
  let A (k : ℕ) := ⋃ j, bad k j
  have level (k : ℕ) : Q.real (A k) ≤ p k := by
    have each (j : G k × G (k+1)) : Q.real (bad k j) ≤ p k / Fintype.card (G k × G (k+1)) := by
      by_cases used : ∃ t, (π k t,π (k+1) t) = j
      · simp only [bad,if_pos used]
        obtain ⟨t,rfl⟩ := used
        exact tail k t
      · simp only [bad,if_neg used,measureReal_empty]
        exact div_nonneg (hp _) (Nat.cast_nonneg _)
    apply (measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun j _ => each j).trans ?_)
    simp only [sum_const,card_univ,nsmul_eq_mul]
    by_cases hz : Fintype.card (G k × G (k+1)) = 0
    · simpa [hz] using hp k
    · rw [mul_div_cancel₀ _ (by exact_mod_cast hz : (Fintype.card (G k × G (k+1)) : ℝ) ≠ 0)]
  apply le_trans (b := Q.real (⋃ k, A k)) _ (real_countable_union_bound Q A p hp hps level)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨t,ht⟩
  by_contra h
  have e (k : ℕ) : |V (k+1) (π (k+1) t) ω - V k (π k t) ω| ≤ rate k := by
    by_contra! lt
    apply h
    refine mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨(π k t,π (k+1) t),?_⟩⟩
    simpa only [bad,if_pos (show ∃ s, (π k s,π (k+1) s) = (π k t,π (k+1) t) from ⟨t,rfl⟩)] using lt
  exact (not_lt_of_ge (chain_path _ _ rate hr hs (lim t ω) e)) ht

end DRSelection.FCLT.Chaining
