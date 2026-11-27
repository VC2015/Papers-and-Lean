import ThresholdEquicontinuity
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

/-- An unselected observation has zero mark. Its outcome can be assigned the
left endpoint of the index interval, so a condition on selected-outcome
strip probabilities suffices even if the unselected outcomes have atoms. -/
noncomputable def selectedOutcome {S : Type*} (D : Set S) [DecidablePred (· ∈ D)] (Y : S → ℝ) (s : S) : ℝ :=
  if s ∈ D then Y s else 0

theorem selected_strip {S : Type*} (D : Set S) [DecidablePred (· ∈ D)] (Y : S → ℝ)
    {l u : ℝ} (hl : 0 ≤ l) :
    selectedOutcome D Y ⁻¹' Ioo l u = D ∩ Y ⁻¹' Ioo l u := by
  ext s
  by_cases hs : s ∈ D
  · simp [selectedOutcome,hs]
  · simp [selectedOutcome,hs,Set.mem_Ioo,not_lt.mpr hl]

theorem selected_cut {S : Type*} {n : ℕ} (D : Set S) [DecidablePred (· ∈ D)]
    (Y : S → ℝ) (b : Fin n → ℝ) (data : Fin n → S) (y : ℝ) (i : Fin n) :
    cut (selectedOutcome D Y ∘ data) (fun j => if data j ∈ D then b j else 0) y i =
      if data i ∈ D ∧ Y (data i) ≤ y then b i else 0 := by
  by_cases hs : data i ∈ D <;> simp [cut,selectedOutcome,hs]

theorem selected_joint_uniform_grid_approximation {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i))
    (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (D : Set S) [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (Y : S → ℝ) (hY : Measurable Y) {M : ℝ}
    (strips : ∀ l u, 0 ≤ l → l ≤ u → u ≤ 1 → P.real (D ∩ Y ⁻¹' Ioo l u) ≤ M*(u-l))
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (b : (n : ℕ) → O → Fin n → ℝ) (mb : ∀ n i, Measurable (fun d => b n d i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n d (i : Fin n), W i.val d ∈ D → |b n d i| ≤ B)
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    let out := selectedOutcome D Y
    let marks (n : ℕ) (d : O) (i : Fin n) := if W i d ∈ D then b n d i else 0
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (μ.prod (Q n)).real {p | ∃ t ∈ Set.Icc (0:ℝ) 1,
      δ < |centered (sampleY W out n p.1) (marks n p.1) (w n) t p.2 -
          centered (sampleY W out n p.1) (marks n p.1) (w n) (unitAnchor m t) p.2|} < κ := by
  let marks (n : ℕ) (d : O) (i : Fin n) := if W i d ∈ D then b n d i else 0
  apply joint_uniform_grid_approximation μ P W mw ind same law (selectedOutcome D Y)
    (hY.ite hD measurable_const) (M := M) _ Q w hw hi hN marks _ hB _ δ κ hδ hκ
  · intro l u hl hlu hu
    rw [selected_strip D Y hl]
    exact strips _ _ hl hlu hu
  · intro n i
    exact (mb n i).ite ((mw i.val) hD) measurable_const
  · intro n d i
    by_cases h : W i.val d ∈ D
    · simpa [marks,h] using hb n d i h
    · simpa [marks,h] using hB
end DRSelection.ThresholdLimit
