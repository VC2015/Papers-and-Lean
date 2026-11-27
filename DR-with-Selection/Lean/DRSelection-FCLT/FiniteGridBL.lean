import CondBLTransfer

/-! Conditional weak convergence on a process space by approximation on a
finite grid. An m-point grid is represented by a finite vector in the supremum
norm. Evaluation and reconstruction are nonexpansive. We combine conditional
weak convergence of the grid vectors with probabilistic control of the
reconstruction errors for the bootstrap process and the target law. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace DRSelection.Bootstrap

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Nonexpansive reconstruction preserves the normalization of a test. -/
noncomputable def BLTest.pullback (h : BLTest E) (R : F → E) (hR : LipschitzWith 1 R) : BLTest F where
  test := h.test ∘ R
  bound := fun f => h.bound (R f)
  lip := by simpa using h.lip.comp hR

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- The full law discrepancy is bounded by the discrepancy on the grid and
the two tails of the reconstruction errors. -/
theorem finite_grid_bound {W : Type*} [MeasurableSpace W] (Q : Measure W)
    [IsProbabilityMeasure Q] (X : W → E)
    (hX : ∀ h : BLTest E, AEStronglyMeasurable (fun w => h.test (X w)) Q)
    (L : Measure E) [IsProbabilityMeasure L] (readout : E → F) (R : F → E)
    (hg : LipschitzWith 1 readout) (hR : LipschitzWith 1 R) {δ : ℝ} (hδ : 0 ≤ δ) :
    lawGap Q X L ≤ lawGap Q (readout ∘ X) (L.map readout) + 2 * δ +
      2 * (Q.real {w | δ < dist (X w) (R (readout (X w)))} +
          L.real {z | δ < dist z (R (readout z))}) := by
  letI : IsProbabilityMeasure (L.map readout) := isProbabilityMeasure_map hg.continuous.measurable.aemeasurable
  apply ciSup_le
  intro h
  let g := h.pullback R hR
  let t := g.pullback readout hg
  have mtest : Measurable t.test := t.lip.continuous.measurable
  have mx : |(∫ w, h.test (X w) ∂Q) - ∫ w, t.test (X w) ∂Q| ≤
       δ + 2 * Q.real {w | δ < dist (X w) (R (readout (X w)))} :=
    coupled_test_bound (Y := fun w => R (readout (X w))) h (hX h) (hX t) hδ
  have ml : |(∫ z, h.test z ∂L) - ∫ z, t.test z ∂L| ≤
      δ + 2 * L.real {z | δ < dist z (R (readout z))} :=
    coupled_test_bound (X := id) (Y := R ∘ readout) h h.lip.continuous.measurable.aestronglyMeasurable
      mtest.aestronglyMeasurable hδ
  have mg := test_gap_le (Q := Q) (X := readout ∘ X) (L := L.map readout) g
  rw [integral_map hg.continuous.measurable.aemeasurable g.lip.continuous.measurable.aestronglyMeasurable] at mg
  change |(∫ w, t.test (X w) ∂Q) - ∫ z, t.test z ∂L| ≤ _ at mg
  rw [abs_sub_comm] at ml
  linarith [abs_sub_le (∫ w, h.test (X w) ∂Q) (∫ w, t.test (X w) ∂Q) (∫ z, h.test z ∂L),
    abs_sub_le (∫ w, t.test (X w) ∂Q) (∫ z, t.test z ∂L) (∫ z, h.test z ∂L)]

/-- On each finite grid assume the conditional multiplier law converges
to the corresponding target marginal. For every process tolerance δ and
tail tolerances κ and η, a common grid must approximate the target with
exceptional mass at most κ. For all sufficiently large samples, the outer
data probability that the conditional reconstruction tail exceeds κ must
be at most η. These hypotheses imply convergence of the full process law. -/
theorem conditional_law_from_finite_grids
    {D V : ℕ → Type*} [∀ n, MeasurableSpace (D n)] [∀ n, MeasurableSpace (V n)]
    (P : (n : ℕ) → Measure (D n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : (n : ℕ) → Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (L : Measure E) [IsProbabilityMeasure L] (X : (n : ℕ) → D n → V n → E)
    (hX : ∀ n d (h : BLTest E), AEStronglyMeasurable (fun v => h.test (X n d v)) (Q n))
    (k : ℕ → ℕ) (readout : (m : ℕ) → E → Fin (k m) → ℝ)
    (R : (m : ℕ) → (Fin (k m) → ℝ) → E)
    (hg : ∀ m, LipschitzWith 1 (readout m)) (hR : ∀ m, LipschitzWith 1 (R m))
    (finiteLimits : ∀ m, VanishesInOuterProbability P (fun n d =>
      lawGap (Q n) (readout m ∘ X n d) (L.map (readout m))))
    (approximation : ∀ δ > 0, ∀ κ > 0, ∀ η > 0, ∃ m,
      L.real {z | δ < dist z (R m (readout m z))} ≤ κ ∧
      ∀ᶠ n in atTop, (P n).real {d |
        κ < (Q n).real {v | δ < dist (X n d v) (R m (readout m (X n d v)))}} ≤ η) :
    VanishesInOuterProbability P (fun n d => lawGap (Q n) (X n d) L) := by
  intro ε hε
  apply tendsto_order.2
  refine ⟨fun l hl => Eventually.of_forall (fun _ => lt_of_lt_of_le hl measureReal_nonneg), ?_⟩
  intro η hη
  let δ := ε / 8
  let κ := ε / 16
  obtain ⟨m,hL,hQ⟩ := approximation δ (by dsimp [δ]; linarith) κ (by dsimp [κ]; linarith)
    (η/2) (by linarith)
  let g (n : ℕ) (d : D n) := lawGap (Q n) (readout m ∘ X n d) (L.map (readout m))
  let p (n : ℕ) (d : D n) := (Q n).real {v | δ < dist (X n d v) (R m (readout m (X n d v)))}
  have hfinite := (finiteLimits m (ε/2) (by linarith)).eventually_lt_const (show 0 < η/2 by linarith)
  filter_upwards [hfinite,hQ] with n hfinite' hQ'
  have hsub : {d | ε < lawGap (Q n) (X n d) L} ⊆ {d | ε/2 < g n d} ∪ {d | κ < p n d} := by
    intro d hd
    by_contra hn
    have h1 : g n d ≤ ε/2 := le_of_not_gt (fun h => hn (Or.inl h))
    have h2 : p n d ≤ κ := le_of_not_gt (fun h => hn (Or.inr h))
    have hb := finite_grid_bound (Q n) (X n d) (hX n d) L (readout m) (R m) (hg m) (hR m)
      (show 0 ≤ δ by dsimp [δ]; linarith)
    change lawGap (Q n) (X n d) L ≤ g n d + 2 * δ + 2 * (p n d + _) at hb
    change ε < lawGap (Q n) (X n d) L at hd
    dsimp only [δ,κ] at *
    linarith
  have hunion := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
  change (P n).real {d | ε/2 < g n d} < η/2 at hfinite'
  change (P n).real {d | κ < p n d} ≤ η/2 at hQ'
  linarith

end DRSelection.Bootstrap
