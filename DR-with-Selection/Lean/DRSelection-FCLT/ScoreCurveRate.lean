import OracleScoreCurve
open MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.FCLT.Brackets DRSelection.FCLT.Chaining
open scoped NNReal
noncomputable section
namespace DRSelection.ScoreLimit
variable {d : ℕ} {S : Type*} [MeasurableSpace S]

/-- A varying parameter changes each coefficient smoothly. The threshold
jump is present only on the selected wage strip. Along a Lipschitz parameter
curve this gives the squared increment bound needed for a continuous target. -/
theorem score_curve_increment (P : Measure S) [IsProbabilityMeasure P]
    (θ : Interval → Fin d → ℝ) (box : ∀ t i, θ t i ∈ Icc 0 1) {T : ℝ≥0} (hθ : LipschitzWith T θ)
    (a b : (Fin d → ℝ) → S → ℝ) (ma : ∀ x, Measurable (a x)) (mb : ∀ x, Measurable (b x))
    (D : Set S) (Y : S → ℝ) (hD : MeasurableSet D) (hY : Measurable Y)
    (L B M : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (coeff : ∀ x z : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → (∀ i, z i ∈ Icc 0 1) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, |x i-z i| ≤ e) → ∀ w,
        |a x w-a z w| ≤ L*e ∧ |b x w-b z w| ≤ L*e)
    (jump : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Icc 0 1) → ∀ w ∈ D, |b x w| ≤ B)
    (stripBound : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (strip D Y l u) ≤ M*(u-l))
    (s t : Interval) :
    (∫ w, (marked (a (θ s)) (b (θ s)) D Y s.val w - marked (a (θ t)) (b (θ t)) D Y t.val w)^2 ∂P)
      ≤ (8*(L*T)^2+2*B^2*M)*|s.val-t.val| := by
  let r := |s.val-t.val|
  have hr : 0 ≤ r := abs_nonneg _
  have h1 : r ≤ 1 := abs_le.mpr ⟨by linarith [s.property.1,t.property.2],by linarith [s.property.2,t.property.1]⟩
  have hsquare : r^2 ≤ r := by nlinarith [mul_nonneg hr (sub_nonneg.mpr h1)]
  have hc := coeff (θ s) (θ t) (box s) (box t) (T*r) (mul_nonneg T.property hr)
    (fun i => (dist_le_pi_dist (θ s) (θ t) i).trans (hθ.dist_le_mul s t))
  have h := (marked_mse P _ _ _ _ D Y hD hY s.val t.val (L*(T*r)) B
    (mul_nonneg hL (mul_nonneg T.property hr)) hB (fun w => (hc w).1) (fun w => (hc w).2)
    (jump _ (box s)) (jump _ (box t)) ⟨ma _,mb _⟩ ⟨ma _,mb _⟩).2
  have hh := rank_distance_bound P D Y hD hY M stripBound s.property t.property
  calc _ ≤ _ := h
       _ ≤ 8*(L*(T*r))^2+2*B^2*(M*r) := by gcongr
       _ = (8*(L*T)^2)*r^2+(2*B^2*M)*r := by ring
       _ ≤ (8*(L*T)^2)*r+(2*B^2*M)*r := by gcongr
       _ = _ := by change _ = (8*(L*T)^2+2*B^2*M)*r; ring

end DRSelection.ScoreLimit
