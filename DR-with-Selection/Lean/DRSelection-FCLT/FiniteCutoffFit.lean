import GaussianChartRoots
import ChartSelection

/-! At a fixed cutoff the observed outcome contributes only its binary
category. Code the inclusive lower category by −1 and the upper category
by 2. Every threshold in [0,1] then reproduces the original observation,
including atoms, and the mass of every selected strip inside [0,1] is zero. -/

open MeasureTheory ProbabilityTheory Filter Set Classical
open DRSelection.Fit DRSelection.Model DRSelection.GaussianDyadic DRSelection.StochasticZ
open DRSelection.FCLT.Brackets DRSelection.FCLT.BracketULLN
open scoped ProbabilityTheory Topology
noncomputable section
namespace DRSelection.FiniteThreshold
variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W] {r q k d : ℕ}

noncomputable def codeCutoff (Y : W → ℝ) (y : ℝ) (w : W) : ℝ := if Y w ≤ y then -1 else 2

theorem measurable_codeCutoff {Y : W → ℝ} (hY : Measurable Y) (y : ℝ) : Measurable (codeCutoff Y y) :=
  Measurable.ite (measurableSet_le hY measurable_const) measurable_const measurable_const

omit [MeasurableSpace W] in
theorem codeCutoff_le (Y : W → ℝ) (y : ℝ) (t : Interval) (w : W) :
    codeCutoff Y y w ≤ (t:ℝ) ↔ Y w ≤ y := by
  by_cases h : Y w ≤ y <;> simp [codeCutoff,h] <;> linarith [t.prop.1,t.prop.2]

omit [MeasurableSpace Z] [MeasurableSpace W] in
theorem row_codeCutoff (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ)
    (y : ℝ) (t : Interval) (x : Vec d) :
    observedEntry A a stage dirs reg D (codeCutoff Y y) t x = observedEntry A a stage dirs reg D Y y x := by
  funext w
  simp only [observedEntry,ScoreIncrements.score,codeCutoff_le]

noncomputable def cutoffPopulation (P : Measure (Z × W)) (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ) (x : Vec d) :=
  ∫ w, observedEntry A a stage dirs reg D Y y x w ∂P

noncomputable def cutoffEmpirical (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → Ω → Z × W)
    (p : ℕ × Ω) (y : ℝ) (x : Vec d) := average X (observedEntry A a stage dirs reg D Y y x) p.1 p.2

private theorem codePopulation (P : Measure (Z × W)) (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ) (t : Interval) :
    populationEntry P A a stage dirs reg D (codeCutoff Y y) t = cutoffPopulation P A a stage dirs reg D Y y := by
  funext x
  unfold populationEntry cutoffPopulation
  rw [row_codeCutoff]

omit [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W] in
private theorem codeEmpirical (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (X : ℕ → Ω → Z × W)
    (p : ℕ × Ω) (y : ℝ) (t : Interval) :
    empiricalEntry A a stage dirs reg D (codeCutoff Y y) X p t = cutoffEmpirical A a stage dirs reg D Y X p y := by
  funext x
  unfold empiricalEntry cutoffEmpirical
  rw [row_codeCutoff]

private noncomputable def codedSample (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Z × W) (mx : ∀ i, Measurable (X i)) (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (y : ℝ) :
    CellSample μ P X D (codeCutoff Y y) := by
  refine ⟨fun _ _ hij => ind.indepFun hij,
    fun i => ⟨(mx i).aemeasurable,(mx 0).aemeasurable,(law i).trans (law 0).symm⟩,
    ⟨(mx 0).aemeasurable,aemeasurable_id,by simp [law]⟩,hD,measurable_codeCutoff hY _,0,le_rfl,?_⟩
  intro l u hl _ hu
  have empty : strip (Prod.snd ⁻¹' D) (codeCutoff Y y ∘ Prod.snd) l u = (∅ : Set (Z × W)) := by
    apply Set.eq_empty_of_subset_empty
    rintro w ⟨_,h₁,h₂⟩
    dsimp only [Function.comp_apply,codeCutoff] at h₁ h₂
    split_ifs at h₁ h₂ <;> linarith
  simp [empty]

/-- A finite list of fixed cutoffs has a joint criterion law uniform on
the parameter box. The law requires no distributional regularity of the
outcome at any of the cutoffs. -/
theorem finite_cutoff_ulln {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure (Z × W)) [IsProbabilityMeasure P] (X : ℕ → Ω → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P) (D : Set W) (hD : MeasurableSet D)
    (Y : W → ℝ) (hY : Measurable Y) (y : Fin m → ℝ)
    (c : Fin m → Fin 3 → Vec d → Z → ℝ) (h : ∀ i, CellRegular (c i)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), ∀ i, ∀ x, InBox x →
      |average X (ScoreIncrements.score D Y (c i) (y i) x) p.1 p.2 -
        ∫ w, ScoreIncrements.score D Y (c i) (y i) x w ∂P| < ε := by
  apply Filter.eventually_all.mpr
  intro i
  let J := codedSample μ P X mx ind law D hD Y hY (y i)
  have u := cell_outer_law μ P X J.ind J.same J.law D hD (codeCutoff Y (y i)) J.hY J.M J.hM J.stripMass
    (c i) (h i) ε he
  let t₀ : Interval := ⟨0,by norm_num⟩
  have eq (x : Vec d) : ScoreIncrements.score D (codeCutoff Y (y i)) (c i) t₀ x =
      ScoreIncrements.score D Y (c i) (y i) x := by
    funext w
    simp only [ScoreIncrements.score,codeCutoff_le]
  filter_upwards [u] with p hp x hx
  simpa only [eq] using hp x hx t₀ t₀.prop

/-- The identified sequential Gaussian likelihood maximizers at a fixed,
arbitrary outcome cutoff are consistent and solve the fitted score
equations with outer probability tending to one. The sampling law may
put positive mass exactly at this cutoff. -/
theorem fixed_cutoff_argmax (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z) [IsProbabilityMeasure P]
    (κ : Kernel Z W) [IsMarkovKernel κ] (X : ℕ → Ω → Z × W) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X μ) (law : ∀ i, μ.map (X i) = P ⊗ₘ κ)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (y : ℝ)
    (reg : Z → Vec k) (mr : Measurable reg) (S : Set (Vec k)) (hS : IsCompact S) (supp : ∀ z, reg z ∈ S)
    (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ) (hz : ∀ j l, A 1 j (Fin.natAdd r l)=0)
    (π : Vec r) (θ : Vec q) (K₁ : Set (Vec r)) (K₂ : Set (Vec q))
    (hk₁ : IsCompact K₁) (box₁ : ∀ x ∈ K₁, InBox x) (in₁ : π ∈ interior K₁)
    (hk₂ : IsCompact K₂) (box₂ : ∀ x ∈ K₂, InBox x) (in₂ : θ ∈ interior K₂)
    (info : Matrix.det (fun i j => cutoffPopulation (P ⊗ₘ κ) (selectionDesign r q A) a .selection
      [Pi.single j 1,Pi.single i 1] reg D Y y π) ≠ 0)
    (cells : CorrectCells P κ D Y y (fun z => indices A a (Fin.append π θ,reg z)))
    (ident : ∀ x ∈ chartSet K₁ K₂, (∀ i, cutoffPopulation (P ⊗ₘ κ) A a (chartStage r q i)
      [Pi.single i 1] reg D Y y x = 0) → x = Fin.append π θ)
    (πhat : ℕ × Ω → Vec r) (fit : ℕ × Ω → Vec q)
    (admit : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), πhat p ∈ K₁ ∧ fit p ∈ K₂)
    (opt₁ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), IsMaxOn
      (cutoffEmpirical (selectionDesign r q A) a .selection [] reg D Y X p y) K₁ (πhat p))
    (opt₂ : ∀ᶠ p in outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure), IsMaxOn
      (fun v => cutoffEmpirical A a .outcome [] reg D Y X p y (Fin.append (πhat p) v)) K₂ (fit p)) :
    let l := outerFilter atTop (fun _ : ℕ => μ.toOuterMeasure)
    let x := Fin.append π θ
    let fitted := fun p => Fin.append (πhat p) (fit p)
    Tendsto fitted l (𝓝 x) ∧ (∀ᶠ p in l, InBox (fitted p)) ∧
      (∀ i, cutoffPopulation (P ⊗ₘ κ) A a (chartStage r q i) [Pi.single i 1] reg D Y y x = 0) ∧
      (∀ᶠ p in l, ∀ i, cutoffEmpirical A a (chartStage r q i) [Pi.single i 1] reg D Y X p y (fitted p) = 0) := by
  let t₀ : Interval := ⟨0,by norm_num⟩
  let data := codedSample μ (P ⊗ₘ κ) X mx ind law D hD Y hY y
  have corr (t : Interval) : CorrectCells P κ D (codeCutoff Y y) t (fun z => indices A a (Fin.append π θ,reg z)) := by
    have e : (codeCutoff Y y) ⁻¹' Iic (t:ℝ) = Y ⁻¹' Iic y := Set.ext (fun w => codeCutoff_le Y y t w)
    unfold CorrectCells
    rw [e]
    exact cells
  obtain ⟨_,_,_,_,center,roots,_,con⟩ := gaussian_chart_roots_from_design μ P κ X D (codeCutoff Y y) data
    reg mr S hS supp A a hz π (fun _ => θ) K₁ K₂ hk₁ box₁ in₁ hk₂ box₂ (fun _ => in₂) t₀
    (by simpa only [codePopulation] using info) corr
    (fun t x hx he => ident x hx (by simpa only [codePopulation] using he))
    πhat (fun p _ => fit p) (admit.mono (fun p h => ⟨h.1,fun _ => h.2⟩))
    (by simpa only [codeEmpirical] using opt₁)
    (opt₂.mono fun p hp t => by simpa only [codeEmpirical] using hp)
  refine ⟨con.tendsto_at t₀,admit.mono (fun p h => append_inBox _ _ (box₁ _ h.1) (box₂ _ h.2)),?_,?_⟩
  · simpa only [codePopulation] using center t₀
  · exact roots.mono (fun p hp => by simpa only [codeEmpirical] using hp t₀)

end DRSelection.FiniteThreshold
