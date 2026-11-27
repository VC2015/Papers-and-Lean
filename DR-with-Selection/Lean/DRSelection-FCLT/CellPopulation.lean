import FittedCellULLN
import DyadicReconstruction

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.ScoreIncrements DRSelection.FCLT.Brackets DRSelection.GaussianDyadic
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {d : ℕ} {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

noncomputable def population (P : Measure (Z × W)) (D : Set W) (Y : W → ℝ)
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (t : Interval) (x : Fin d → ℝ) : ℝ :=
  ∫ w, score D Y c t x w ∂P

theorem population_param (P : Measure (Z × W)) [IsProbabilityMeasure P] (D : Set W)
    (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (h : CellRegular c)
    (t : Interval) (x z : Fin d → ℝ) (hx : InBox x) (hz : InBox z) :
    dist (population P D Y c t x) (population P D Y c t z) ≤ h.L * dist x z := by
  rw [Real.dist_eq,population,population,← integral_sub (cell_integrable P D hD Y hY c h t x hx)
      (cell_integrable P D hD Y hY c h t z hz)]
  simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := P) (f := fun w => score D Y c t x w - score D Y c t z w)
      (.of_forall (fun w => fixed_cell_lipschitz D Y c h t x z hx hz w)))

theorem population_threshold (P : Measure (Z × W)) [IsProbabilityMeasure P] (D : Set W)
    (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (M : ℝ)
    (stripMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      P.real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l))
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (h : CellRegular c)
    (s t : Interval) (x : Fin d → ℝ) (hx : InBox x) :
    dist (population P D Y c s x) (population P D Y c t x) ≤ (2*h.B*M)*dist s t := by
  classical
  wlog ord : s ≤ t generalizing s t
  · rw [dist_comm s t,dist_comm (population _ _ _ _ _ _)]
    exact this t s (le_of_not_ge ord)
  let A : Set (Z × W) := strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) s t
  have mA : MeasurableSet A := (hD.preimage measurable_snd).inter
    ((measurableSet_lt measurable_const (hY.comp measurable_snd)).inter
      (measurableSet_le (hY.comp measurable_snd) measurable_const))
  have bd (w : Z × W) :
      |score D Y c s x w-score D Y c t x w| ≤ A.indicator (fun _ => 2*h.B) w := by
    by_cases hd : w.2 ∈ D <;> by_cases hs : Y w.2 ≤ s <;> by_cases ht : Y w.2 ≤ t
    all_goals try simp [score,A,strip,hd,hs,ht,lt_of_not_ge,Set.indicator,not_lt_of_ge,h.hB]
    all_goals try exact (ht (hs.trans ord)).elim
    all_goals try exact (abs_sub _ _).trans (by linarith [h.bounded 0 x hx w.1,h.bounded 1 x hx w.1])

  rw [Real.dist_eq,population,population,← integral_sub (cell_integrable P D hD Y hY c h s x hx)
    (cell_integrable P D hD Y hY c h t x hx)]
  have cmp := (abs_integral_le_integral_abs (μ := P)).trans
    (integral_mono ((cell_integrable P D hD Y hY c h s x hx).sub (cell_integrable P D hD Y hY c h t x hx)).abs
      ((integrable_const (2*h.B)).indicator mA) bd)
  rw [integral_indicator_const _ mA,smul_eq_mul] at cmp
  have b := mul_le_mul_of_nonneg_right (stripMass s t s.prop.1 ord t.prop.2)
    (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) h.hB)
  have he : dist s t = t.val-s.val := by
    change |s.val-t.val| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from ord))]
    ring
  rw [he]
  exact cmp.trans (b.trans_eq (by ring))

/-- The selected-strip probability bound yields joint continuity of the
population criterion and of every Jacobian coordinate on the parameter box. -/
theorem population_continuousOn (P : Measure (Z × W)) [IsProbabilityMeasure P] (D : Set W)
    (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (M : ℝ) (hM : 0 ≤ M)
    (stripMass : ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ 1 →
      P.real (strip (Prod.snd ⁻¹' D) (Y ∘ Prod.snd) l u) ≤ M*(u-l))
    (c : Fin 3 → (Fin d → ℝ) → Z → ℝ) (h : CellRegular c) :
    ContinuousOn (fun p : Interval × (Fin d → ℝ) => population P D Y c p.1 p.2)
      (univ ×ˢ {x | InBox x}) := by
  let C := 2*h.B*M + h.L
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) h.hB) hM) h.hL
  apply LipschitzOnWith.continuousOn (K := ⟨C,hC⟩)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro p hp q hq
  change dist _ _ ≤ C * dist p q
  apply (dist_triangle _ (population P D Y c q.1 p.2) _).trans
  have h1 := population_threshold P D hD Y hY M stripMass c h p.1 q.1 p.2 hp.2
  have h2 := population_param P D hD Y hY c h q.1 p.2 q.2 hp.2 hq.2
  exact (add_le_add h1 h2).trans (by
    dsimp [C]
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (mul_nonneg (by norm_num) h.hB) hM))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h.hL))

end DRSelection.Fit
