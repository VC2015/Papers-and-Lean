import ExtremalQR.PaperSampling
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.PointProcess

/-- Subtracting the reference regression line is a measurable transformation
of the full observation. Meyer tests still use the normalized residual. -/
theorem residual_sampling {Ω D : Type*} [MeasurableSpace Ω] [TopologicalSpace D] [MeasurableSpace D]
    (P : Measure Ω) (W : ℕ → Ω → ℝ × D) (mW : ∀ i, Measurable (W i))
    (line : D → ℝ) (ml : Measurable line) (ν : Measure (ℝ × D))
    (h : ℝ → ℝ) (norm : ℕ → ℝ × D → ℝ × D) :
    let f := fun z : ℝ × D => (z.1-line z.2,z.2)
    let Z := fun i => f ∘ W i
    (iIndepFun W P ∨
      ((∀ k, P.map (fun w i => W (k+i) w) = P.map (fun w i => W i w)) ∧
       (∃ α : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ ∀ k g U, MeasurableSet[observationField W (Iic k)] U →
          ∀ V, MeasurableSet[observationField W (Ici (k+g))] V → |P.real (U ∩ V)-P.real U*P.real V| ≤ α g) ∧
       MeyerOnOpenTests P ν Z h norm)) →
    (iIndepFun Z P ∨ StationarySampling P ν Z h norm) := by
  intro f Z sample
  have mf : Measurable f := (measurable_fst.sub (ml.comp measurable_snd)).prodMk measurable_snd
  rcases sample with ind | ⟨stat,⟨α,lim,mix⟩,meyer⟩
  · exact Or.inl (ind.comp (fun _ => f) (fun _ => mf))
  have fields (I : Set ℕ) : observationField Z I ≤ observationField W I := by
    apply iSup_le
    intro i
    apply le_trans _ (le_iSup (fun j : I => MeasurableSpace.comap (W j) inferInstance) i)
    rintro U ⟨S,hS,rfl⟩
    exact ⟨f ⁻¹' S,mf hS,rfl⟩
  refine Or.inr ⟨?_,⟨α,lim,fun k g U hU V hV => mix k g U (fields _ _ hU) V (fields _ _ hV)⟩,meyer⟩
  intro k
  let trans := fun (v : ℕ → ℝ × D) i => f (v i)
  have mt : Measurable trans := measurable_pi_lambda _ fun i => mf.comp (measurable_pi_apply i)
  have eq := congrArg (Measure.map trans) (stat k)
  rwa [Measure.map_map mt (measurable_pi_lambda _ fun i => mW (k+i)),
    Measure.map_map mt (measurable_pi_lambda _ mW)] at eq
end ExtremalQR.PointProcess
