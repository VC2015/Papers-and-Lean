import DonskerUnion
import DonskerFitted

/-! Identification of the rows in the single union experiment with the
actual score and covariate paths used by the fitted delta method. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.JointScore
open DRSelection.JointBootstrap DRSelection.OracleBootstrap DRSelection.TwoClass DRSelection.Bootstrap
open scoped Topology ProbabilityTheory BoundedContinuousFunction
noncomputable section
namespace DRSelection.IntervalDR

variable {d : ℕ} {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- Place a finite vector of threshold processes and any bounded covariate
process on a single disjoint index class. -/
noncomputable def packClass (p : ClassState d I) : PairPath (Fin d × Time) I :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (Sum.elim (fun x : Fin d × Time => p.1 x.1 x.2) (fun i => p.2 i)) (‖p.1‖ + ‖p.2‖) (by
      rintro (⟨j,t⟩ | i)
      · exact ((p.1 j).norm_coe_le_norm t).trans (((norm_le_pi_norm p.1 j)).trans (le_add_of_nonneg_right (norm_nonneg _)))
      · exact (p.2.norm_coe_le_norm i).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem unpack_pack_class (p : ClassState d I) : scoreAndCovariates d I (packClass p) = p := by
  apply Prod.ext
  · funext j
    ext t
    rfl
  · ext i
    rfl

variable {Ω Z W : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : ProbabilityMeasure Ω} {P : Measure Z} [IsProbabilityMeasure P] {κ : Kernel Z W} [IsMarkovKernel κ]
  {r q k : ℕ}

/-- One row of the experiment, indexed by the score coordinate and cutoff
or by a covariate function. -/
noncomputable def selectionClassRow
    (G : Fin d → OracleCoordinate d (Z × W) (P ⊗ₘ κ)) (m : Z → (I →ᵇ ℝ)) (z : Z × W) :
    PairPath (Fin d × Time) I :=
  packClass ((fun j => oracleRow (G j).θ (G j).a (G j).b (G j).D (G j).Y (G j).K (G j).bound z), m z.1)

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] in
theorem selection_class_row_measurable (G : Fin d → OracleCoordinate d (Z × W) (P ⊗ₘ κ))
    (m : Z → (I →ᵇ ℝ)) (hm : ∀ i, Measurable (fun z => m z i)) (t : (Fin d × Time) ⊕ I) :
    Measurable (fun z => selectionClassRow G m z t) := by
  rcases t with ⟨j,t⟩ | i
  · exact (G j).measurable t.val
  · exact (hm i).comp measurable_fst

theorem selection_class_row_lp (G : Fin d → OracleCoordinate d (Z × W) (P ⊗ₘ κ))
    (m : Z → (I →ᵇ ℝ)) (h2 : ∀ i, MemLp (fun z => m z i) 2 P) (t : (Fin d × Time) ⊕ I) :
    MemLp (fun z => selectionClassRow G m z t) 2 (P ⊗ₘ κ) := by
  rcases t with ⟨j,t⟩ | i
  · exact (G j).lp t.val
  · exact covariate_row_L2 (h2 i)

/-- The normalized observations in the common-class CLT, including the
population centering for the covariate coordinate, are exactly the inputs
to the fitted delta theorem. -/
theorem empirical_class_row (s : Design μ P κ r q k)
    (G : Fin d → OracleCoordinate d (Z × W) (P ⊗ₘ κ))
    (m : Z → (I →ᵇ ℝ)) (hm : ∀ i, Measurable (fun z => m z i)) (bounded)
    (n : ℕ) (o : Ω) (t : (Fin d × Time) ⊕ I) :
    packClass (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m (populationClass P m bounded) n o) t =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (selectionClassRow G m (s.X i.val o) t -
        ∫ z, selectionClassRow G m z t ∂(P ⊗ₘ κ)) := by
  rcases t with ⟨j,t⟩ | j
  · rfl
  · change (empiricalClass s m (populationClass P m bounded) n o) j =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, (m (s.X i.val o).1 j - ∫ z : Z × W, m z.1 j ∂(P ⊗ₘ κ))
    have h : (P ⊗ₘ κ).map Prod.fst = P := Measure.fst_compProd P κ
    have eq := integral_map (μ := P ⊗ₘ κ) measurable_fst.aemeasurable (hm j).aestronglyMeasurable
    rw [h] at eq
    simp only [empiricalClass,BoundedContinuousFunction.smul_apply,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.sub_apply,populationClass_apply,smul_eq_mul,eq]

/-- The same centered multipliers applied to the common rows give the
oracle score perturbation and the signed covariate increment, pointwise. -/
theorem shared_class_draw (s : Design μ P κ r q k)
    (G : Fin d → OracleCoordinate d (Z × W) (P ⊗ₘ κ)) (m : Z → (I →ᵇ ℝ))
    {n : ℕ} {V : Type*} (w : Fin n → V → ℝ) (o : Ω) (v : V) :
    scoreAndCovariates d I (sharedSum (fun i : Fin n => selectionClassRow G m (s.X i.val o)) w v) =
      (oracleStack G s.X o w v, multiplierClass s m w o v) := by
  apply Prod.ext
  · funext j
    ext t
    rw [scoreAndCovariates_score]
    simp only [sharedSum,oracleStack,jointPathSum,pathSum,BoundedContinuousFunction.sum_apply,
      BoundedContinuousFunction.smul_apply]
    rfl
  · ext i
    rw [scoreAndCovariates_covariate]
    simp only [sharedSum,multiplierClass,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]
    rfl

/-- A single law on the union supplies both raw convergence inputs of the
fitted coefficient and covariate delta method. -/
theorem fitted_class_limits_from_union (s : Design μ P κ r q k)
    (G : Fin d → OracleCoordinate d (Z × W) (P ⊗ₘ κ)) (m : Z → (I →ᵇ ℝ)) (mean : I →ᵇ ℝ)
    [MeasurableSpace (ClassState d I)] [BorelSpace (ClassState d I)]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (w : ∀ n, Fin n → V n → ℝ) (ν : ProbabilityMeasure (PairPath (Fin d × Time) I)) :
    let Y := fun n o => (ordinaryPaths (P ⊗ₘ κ) G s.X n o, empiricalClass s m mean n o)
    let U := fun n o => sharedSum (fun i : Fin n => selectionClassRow G m (s.X i.val o)) (w n)
    let target := (ν : Measure (PairPath (Fin d × Time) I)).map (scoreAndCovariates d I)
    (∀ h : PairPath (Fin d × Time) I →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (packClass (Y n o))))
       atTop (𝓝 (∫ z, h z ∂(ν : Measure _)))) →
    VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n) (U n o) (ν : Measure _)) →
    (∀ h : ClassState d I →ᵇ ℝ, Tendsto (fun n => OuterWeak.upper μ (fun o => h (Y n o))) atTop (𝓝 (∫ z, h z ∂target))) ∧
    VanishesInOuterProbability (fun _ => (μ : Measure Ω)) (fun n o => lawGap (Q n)
      (fun v => (oracleStack G s.X o (w n) v, multiplierClass s m (w n) o v)) target) := by
  intro Y U target ordinary multiplier
  have h := union_linear_image (μ : Measure Ω) Q (fun n o => packClass (Y n o)) U ν (scoreAndCovariates d I)
    ordinary multiplier
  simpa only [U,unpack_pack_class,shared_class_draw] using h

end DRSelection.IntervalDR
