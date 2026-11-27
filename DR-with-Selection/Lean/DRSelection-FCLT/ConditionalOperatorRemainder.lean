import ConditionalOperator

open Set Filter MeasureTheory
open DRSelection.Bootstrap
open scoped Topology
noncomputable section
namespace DRSelection.JointBootstrap

/-- Two successive conditional approximations have a negligible total
distance, including when neither tail event is measurable in the data. -/
theorem conditional_remainder_add {O : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
    (P : ∀ n, Measure (O n)) [∀ n, IsProbabilityMeasure (P n)] {V : ℕ → Type*}
    [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    {E : Type*} [PseudoMetricSpace E] (X Y Z : ∀ n, O n → V n → E)
    (xy : ∀ δ > (0:ℝ), VanishesInOuterProbability P (fun n o =>
      (Q n).real {v | δ < dist (X n o v) (Y n o v)}))
    (yz : ∀ δ > (0:ℝ), VanishesInOuterProbability P (fun n o =>
      (Q n).real {v | δ < dist (Y n o v) (Z n o v)})) :
    ∀ δ > (0:ℝ), VanishesInOuterProbability P (fun n o =>
      (Q n).real {v | δ < dist (X n o v) (Z n o v)}) := by
  intro δ hδ κ hκ
  let A := fun n o => {v | δ/2 < dist (X n o v) (Y n o v)}
  let B := fun n o => {v | δ/2 < dist (Y n o v) (Z n o v)}
  have sub n o : {v | δ < dist (X n o v) (Z n o v)} ⊆ A n o ∪ B n o := by
    intro v ex
    by_contra! h
    have a : dist (X n o v) (Y n o v) ≤ δ/2 := le_of_not_gt (fun hh => h (Or.inl hh))
    have b : dist (Y n o v) (Z n o v) ≤ δ/2 := le_of_not_gt (fun hh => h (Or.inr hh))
    exact (not_lt_of_ge ((dist_triangle _ _ _).trans ((add_le_add a b).trans_eq (add_halves _)))) ex
  have lim := (xy _ (half_pos hδ) _ (half_pos hκ)).add (yz _ (half_pos hδ) _ (half_pos hκ))
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [add_zero] using lim)
  intro n
  refine le_trans (b := (P n).real ({o | κ/2 < (Q n).real (A n o)} ∪ {o | κ/2 < (Q n).real (B n o)}))
    (measureReal_mono ?_) (measureReal_union_le _ _)
  intro o ex
  by_contra! h
  have a : (Q n).real (A n o) ≤ κ/2 := le_of_not_gt (fun hh => h (Or.inl hh))
  have b : (Q n).real (B n o) ≤ κ/2 := le_of_not_gt (fun hh => h (Or.inr hh))
  have upper := (measureReal_mono (μ := Q n) (sub n o)).trans ((measureReal_union_le _ _).trans
    ((add_le_add a b).trans_eq (add_halves _)))
  exact (not_lt_of_ge upper) ex

end DRSelection.JointBootstrap
