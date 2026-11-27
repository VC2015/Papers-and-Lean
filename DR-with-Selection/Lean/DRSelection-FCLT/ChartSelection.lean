import GaussianTwoStepFit

open MeasureTheory ProbabilityTheory Filter Set
open DRSelection.Model DRSelection.GaussianDyadic
open scoped Topology ContDiff
noncomputable section
namespace DRSelection.Fit
variable {r q k : ℕ}

noncomputable def selectionDesign (r q : ℕ) (A : Fin 3 → Fin k → Fin (r+q) → ℝ) :
    Fin 3 → Fin k → Fin r → ℝ := fun i j l => A i j (Fin.castAdd q l)

noncomputable def firstCoordinates (r q : ℕ) : Vec (r+q) →L[ℝ] Vec r :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd q j)

noncomputable def chartStage (r q : ℕ) : Fin (r+q) → Stage :=
  Fin.addCases (fun _ => Stage.selection) (fun _ => Stage.outcome)

@[simp] theorem chartStage_left (i : Fin r) : chartStage r q (Fin.castAdd q i) = .selection := by
  simp [chartStage]

@[simp] theorem chartStage_right (i : Fin q) : chartStage r q (Fin.natAdd r i) = .outcome := by
  simp [chartStage]

/-- The two admissible parameter sets form a single compact parameter set
when represented in the common coordinate order, first stage followed by
second stage. -/
noncomputable def chartSet (K₁ : Set (Vec r)) (K₂ : Set (Vec q)) : Set (Vec (r+q)) :=
  (fun w : Vec r × Vec q => Fin.append w.1 w.2) '' (K₁ ×ˢ K₂)

theorem chartSet_compact {K₁ : Set (Vec r)} {K₂ : Set (Vec q)} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    IsCompact (chartSet K₁ K₂) := by
  apply (h₁.prod h₂).image
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simpa using (continuous_apply i).comp (continuous_fst (X := Vec r) (Y := Vec q))
  | right i => simpa using (continuous_apply i).comp (continuous_snd (X := Vec r) (Y := Vec q))

theorem chartSet_box {K₁ : Set (Vec r)} {K₂ : Set (Vec q)} (h₁ : ∀ x ∈ K₁, InBox x)
    (h₂ : ∀ x ∈ K₂, InBox x) (x : Vec (r+q)) (hx : x ∈ chartSet K₁ K₂) : InBox x := by
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hx
  exact append_inBox _ _ (h₁ _ ha) (h₂ _ hb)

theorem append_mem_chartSet {K₁ : Set (Vec r)} {K₂ : Set (Vec q)} {x : Vec r} {y : Vec q}
    (hx : x ∈ K₁) (hy : y ∈ K₂) : Fin.append x y ∈ chartSet K₁ K₂ :=
  ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem firstCoordinates_append (x : Vec r) (y : Vec q) : firstCoordinates r q (Fin.append x y) = x := by
  funext j
  exact Fin.append_left _ _ j

theorem selection_predictor_chart (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (x : Vec (r+q)) (z : Vec k) :
    predictor A a 1 (x,z) = predictor (selectionDesign r q A) a 1 (firstCoordinates r q x,z) := by
  unfold predictor
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_add]
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

/-- All repeated parameter derivatives of the full selection log likelihood
factor through its first coordinates. Its selection predictor excludes the
second block, while the outcome and sorting predictors may use either block. -/
theorem selection_entry_chart (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (dirs : List (Vec (r+q))) (cell : Fin 3)
    (x : Vec (r+q)) (z : Vec k) :
    likelihoodEntry A a .selection dirs cell (x,z) =
      likelihoodEntry (selectionDesign r q A) a .selection (dirs.map (firstCoordinates r q)) cell
        (firstCoordinates r q x,z) := by
  induction dirs generalizing x with
  | nil =>
    simp only [List.map_nil,likelihoodEntry,parameterEntry,Function.comp_apply,contribution,if_pos rfl]
    by_cases h : cell = 2 <;> simp [h,logProbability,probability,indices,selection_predictor_chart A a hz]
  | cons v vs ih =>
    let f := fun (u : Vec r) => likelihoodEntry (selectionDesign r q A) a .selection
      (vs.map (firstCoordinates r q)) cell (u,z)
    have smooth : Differentiable ℝ f :=
      ((smooth_likelihoodEntry (selectionDesign r q A) a .selection _ cell).comp
        (contDiff_id.prodMk (contDiff_const (c:=z)))).differentiable (by simp)
    change (fderiv ℝ (fun u => likelihoodEntry A a .selection vs cell (u,z)) x) v =
      (fderiv ℝ f (firstCoordinates r q x)) (firstCoordinates r q v)
    rw [show (fun u => likelihoodEntry A a .selection vs cell (u,z)) = f ∘ firstCoordinates r q from funext ih]
    rw [((smooth _).hasFDerivAt.comp x (firstCoordinates r q).hasFDerivAt).fderiv]
    rfl

theorem selection_observed_chart {Z W : Type*} (A : Fin 3 → Fin k → Fin (r+q) → ℝ) (a : Fin 3 → Fin k → ℝ)
    (hz : ∀ j l, A 1 j (Fin.natAdd r l) = 0) (dirs : List (Vec (r+q))) (reg : Z → Vec k)
    (D : Set W) (Y : W → ℝ) (t : ℝ) (x : Vec (r+q)) :
    observedEntry A a .selection dirs reg D Y t x =
      observedEntry (selectionDesign r q A) a .selection (dirs.map (firstCoordinates r q)) reg D Y t
        (firstCoordinates r q x) := by
  funext w
  unfold observedEntry DRSelection.ScoreIncrements.score
  split_ifs <;> apply selection_entry_chart _ _ hz

theorem firstCoordinates_single (i : Fin r) :
    firstCoordinates r q (Pi.single (Fin.castAdd q i) 1) = Pi.single i 1 := by
  funext j
  change (Pi.single (Fin.castAdd q i) 1 : Vec (r+q)) (Fin.castAdd q j) = _
  by_cases h : i = j
  · subst j; simp
  · have hij : Fin.castAdd q i ≠ Fin.castAdd q j := fun he => h (Fin.castAdd_inj.mp he)
    simp [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne hij.symm]

theorem zero_append_single (i : Fin q) :
    Fin.append (0 : Vec r) (Pi.single i 1) = Pi.single (Fin.natAdd r i) 1 := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    have dis : Fin.castAdd q j ≠ Fin.natAdd r i := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    simp [Pi.single_eq_of_ne dis]
  | right j =>
    by_cases h : j = i
    · subst j; simp
    · have hij : Fin.natAdd r j ≠ Fin.natAdd r i := by
        intro he
        apply h
        apply Fin.ext
        have hv := congrArg Fin.val he
        change r + j.val = r + i.val at hv
        omega
      simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne hij]

@[simp] theorem firstCoordinates_single_right (i : Fin q) :
    firstCoordinates r q (Pi.single (Fin.natAdd r i) 1) = 0 := by
  rw [← zero_append_single i,firstCoordinates_append]

end DRSelection.Fit
