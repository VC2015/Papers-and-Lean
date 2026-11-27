import ChartSelection

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.GaussianDyadic DRSelection.StochasticZ DRSelection.Model
open scoped Topology
noncomputable section
namespace DRSelection.Fit
variable {r q k : ℕ} {Z W O : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace O]

theorem population_block_score_zero {s d : ℕ} (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ) (stage : Stage)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (t : Interval)
    (K : Set (Vec s)) (x : Vec s) (hx : x ∈ interior K)
    (chart : Vec s → Vec d) (push : Vec s → Vec d)
    (aff : ∀ b : ℝ, ∀ v, chart (x+b • v) = chart x+b • push v)
    (hmax : IsMaxOn (fun y => populationEntry P A a stage [] reg D Y t (chart y)) K x)
    (v : Vec s) : populationEntry P A a stage [push v] reg D Y t (chart x) = 0 := by
  let f := fun y => populationEntry P A a stage [] reg D Y t (chart y)
  let g := fun b : ℝ => x+b • v
  have hF : IsLocalMax f x := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hx)
  have hm : IsLocalMax (f ∘ g) 0 := by
    apply IsLocalMax.comp_continuous
    · simpa only [g,zero_smul,add_zero] using hF
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  apply hm.hasDerivAt_eq_zero
  have de := population_entry_derivative P A a stage [] reg mr S hS supp D hD Y hY t (chart x) (push v)
  simpa only [f,g,Function.comp_def,populationEntry,aff] using de

/-- The same chart gives a centered population score at the identified
interior maximizers. Differentiation of each actual population likelihood
under the integral supplies the corresponding score coordinate. -/
theorem gaussian_chart_center (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ) (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0)
    (π : Vec r) (θ : Interval → Vec q) (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (id₁ : IdentifiedMaximum (populationEntry P (selectionDesign r q A) a .selection [] reg D Y) (fun _ => π) K₁)
    (id₂ : IdentifiedMaximum (fun t x => populationEntry P A a .outcome [] reg D Y t (Fin.append π x)) θ K₂) :
    ∀ t i, populationEntry P A a (chartStage r q i) [Pi.single i 1] reg D Y t (Fin.append π (θ t)) = 0 := by
  intro t i
  induction i using Fin.addCases with
  | left i =>
    rw [chartStage_left]
    unfold populationEntry
    rw [selection_observed_chart _ _ hz]
    simp only [List.map_cons,List.map_nil,firstCoordinates_single,firstCoordinates_append]
    exact population_block_score_zero P (selectionDesign r q A) a .selection reg mr S hS supp D hD Y hY t
      K₁ π (id₁.interior t) id id (by intros; rfl) (id₁.max t) (Pi.single i 1)
  | right i =>
    rw [chartStage_right]
    rw [← zero_append_single i]
    apply population_block_score_zero P A a .outcome reg mr S hS supp D hD Y hY t K₂ (θ t)
      (id₂.interior t) (Fin.append π) (Fin.append (0 : Vec r)) _ (id₂.max t)
    intro b v
    funext j
    induction j using Fin.addCases <;> simp

/-- The sequential sample maximizers satisfy the empirical first-order
conditions of a single stacked system in the common affine chart. Compact
admissibility and uniform consistency apply to the same fitted vector. -/
theorem gaussian_stacked_fit (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → O → Z × W) (D : Set W) (Y : W → ℝ) (data : CellSample μ P X D Y)
    (reg : Z → Vec k) (mreg : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0)
    (π : Vec r) (θ : Interval → Vec q) (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (id₁ : IdentifiedMaximum (populationEntry P (selectionDesign r q A) a .selection [] reg D Y) (fun _ => π) K₁)
    (id₂ : IdentifiedMaximum (fun t x => populationEntry P A a .outcome [] reg D Y t (Fin.append π x)) θ K₂)
    (πhat : ℕ × O → Vec r) (fit : ℕ × O → Interval → Vec q)
    (admissible : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      πhat p ∈ K₁ ∧ ∀ t, fit p t ∈ K₂)
    (opt₁ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      IsMaxOn (empiricalEntry (selectionDesign r q A) a .selection [] reg D Y X p ⟨0,by norm_num⟩) K₁ (πhat p))
    (opt₂ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure),
      ∀ t, IsMaxOn (fun v => empiricalEntry A a .outcome [] reg D Y X p t (Fin.append (πhat p) v)) K₂ (fit p t)) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    let truth := fun t => Fin.append π (θ t)
    let fitted := fun p t => Fin.append (πhat p) (fit p t)
    Continuous θ ∧ TendstoUniformly fitted truth l ∧
      (∀ t, truth t ∈ chartSet K₁ K₂) ∧ (∀ᶠ p in l, ∀ t, fitted p t ∈ chartSet K₁ K₂) ∧
      (∀ᶠ p in l, ∀ t i, empiricalEntry A a (chartStage r q i) [Pi.single i 1] reg D Y X p t (fitted p t) = 0) := by
  intro l truth fitted
  obtain ⟨ct,con,first,second⟩ := gaussian_two_step_fit μ P X D Y data reg mreg S hS supp
    (selectionDesign r q A) a A a π θ K₁ K₂ id₁ id₂ πhat fit admissible opt₁ opt₂
  refine ⟨ct,con,fun t => append_mem_chartSet (interior_subset (id₁.interior t)) (interior_subset (id₂.interior t)),
    admissible.mono (fun p h t => append_mem_chartSet h.1 (h.2 t)),?_⟩
  filter_upwards [first,second] with p hp hq t i
  induction i using Fin.addCases with
  | left i =>
    rw [chartStage_left]
    unfold empiricalEntry
    rw [selection_observed_chart A a hz]
    simp only [List.map_cons,List.map_nil,firstCoordinates_single,fitted,firstCoordinates_append]
    exact hp t (Pi.single i 1)
  | right i =>
    rw [chartStage_right]
    rw [← zero_append_single i]
    exact hq t (Pi.single i 1)

end DRSelection.Fit
