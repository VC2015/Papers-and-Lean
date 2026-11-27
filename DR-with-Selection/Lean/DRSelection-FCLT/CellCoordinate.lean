import OracleCoordinate
import FittedHessianField

open MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.FCLT.Brackets DRSelection.FCLT.Chaining DRSelection.JointScore
open DRSelection.ScoreIncrements
open scoped NNReal
noncomputable section
namespace DRSelection.Fit

variable {d : ℕ} {O Z W : Type*} [MeasurableSpace O] [MeasurableSpace Z] [MeasurableSpace W]
variable {μ : Measure O} [IsProbabilityMeasure μ] {P : Measure (Z × W)} [IsProbabilityMeasure P]
    {X : ℕ → O → Z × W} {D : Set W} {Y : W → ℝ}

private noncomputable def baseCell (D : Set W) (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (x : Fin d → ℝ) (w : Z × W) := by
  classical
  exact if w.2 ∈ D then c 1 (boxValue x) w.1 else c 2 (boxValue x) w.1

private noncomputable def jumpCell (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (x : Fin d → ℝ) (w : Z × W) := c 0 (boxValue x) w.1-c 1 (boxValue x) w.1

omit [MeasurableSpace Z] [MeasurableSpace W] in
private theorem marked_eq_cell (D : Set W) (Y : W → ℝ) (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (x : Fin d → ℝ) (hx : InBox x) (y : ℝ) :
    marked (baseCell D c x) (jumpCell c x) (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) y =
      score D Y c y x := by
  classical
  funext w
  by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
    simp [score,marked,baseCell,jumpCell,hd,hy,boxValue_eq hx,Function.comp_apply]

/-- The selected-above-threshold cell and the unselected cell form the
baseline. Crossing the threshold changes a selected observation's score by
the difference between its two selected-cell values. -/
noncomputable def cellCoordinate (data : CellSample μ P X D Y) (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (h : CellRegular c) (θ : Interval → Fin d → ℝ) (box : ∀ t, InBox (θ t))
    {T : ℝ≥0} (curve : LipschitzWith T θ) : OracleCoordinate d (Z×W) P := by
  classical
  refine {
    θ := θ, box := box, T := T, curve := curve, a := baseCell D c, b := jumpCell c,
    D := Prod.snd ⁻¹' D, Y := Y ∘ Prod.snd, hD := data.hD.preimage measurable_snd,
    hY := data.hY.comp measurable_snd, meas := ?_, L := 2*h.L, B := 2*h.B, M := data.M,
    hL := mul_nonneg (by norm_num) h.hL, hB := mul_nonneg (by norm_num) h.hB, hM := data.hM,
    lip := ?_, jump := ?_, stripBound := data.stripMass, K := h.B, bound := ?_ }
  · intro x
    exact ⟨((h.measurable 1 _ (boxValue_mem x)).comp measurable_fst).ite
      (data.hD.preimage measurable_snd) ((h.measurable 2 _ (boxValue_mem x)).comp measurable_fst),
      ((h.measurable 0 _ (boxValue_mem x)).comp measurable_fst).sub
        ((h.measurable 1 _ (boxValue_mem x)).comp measurable_fst)⟩
  · intro x z hx hz e he hc w
    have close : dist x z ≤ e := (dist_pi_le_iff he).mpr hc
    have one (i : Fin 3) : |c i x w.1-c i z w.1| ≤ h.L*e :=
      (h.lipschitz i _ _ hx hz w.1).trans (mul_le_mul_of_nonneg_left close h.hL)
    have le2 : h.L*e ≤ 2*h.L*e := by nlinarith [mul_nonneg h.hL he]
    constructor
    · dsimp only [baseCell]
      rw [boxValue_eq hx,boxValue_eq hz]
      split_ifs <;> exact (one _).trans le2
    · dsimp only [jumpCell]
      rw [boxValue_eq hx,boxValue_eq hz]
      rw [show c 0 x w.1-c 1 x w.1-(c 0 z w.1-c 1 z w.1) =
        (c 0 x w.1-c 0 z w.1) - (c 1 x w.1-c 1 z w.1) by ring]
      exact (abs_sub _ _).trans (by linarith [one 0,one 1])
  · intro x hx w _
    unfold jumpCell
    rw [boxValue_eq hx]
    exact (abs_sub _ _).trans (by linarith [h.bounded 0 x hx w.1,h.bounded 1 x hx w.1])
  · intro t w
    rw [marked_eq_cell D Y c _ (box t)]
    unfold score
    split_ifs <;> exact h.bounded _ _ (box t) _

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- On the box, both the true and the fitted marked-score evaluations are
exactly the observed three-cell score at each threshold. -/
theorem cellCoordinate_box (data : CellSample μ P X D Y) (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (h : CellRegular c) (θ : Interval → Fin d → ℝ) (box : ∀ t, InBox (θ t))
    {T : ℝ≥0} (curve : LipschitzWith T θ) (x : Fin d → ℝ) (hx : InBox x) (y : ℝ) :
    let G := cellCoordinate data c h θ box curve
    marked (G.a x) (G.b x) G.D G.Y y = score D Y c y x :=
  marked_eq_cell D Y c x hx y

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
@[simp] theorem cellCoordinate_eval (data : CellSample μ P X D Y) (c : Fin 3 → (Fin d → ℝ) → Z → ℝ)
    (h : CellRegular c) (θ : Interval → Fin d → ℝ) (box : ∀ t, InBox (θ t))
    {T : ℝ≥0} (curve : LipschitzWith T θ) (t : Interval) :
    (cellCoordinate data c h θ box curve).eval t = score D Y c t (θ t) :=
  cellCoordinate_box data c h θ box curve _ (box t) _

end DRSelection.Fit
