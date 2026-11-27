import JointScoreMoments
import TwoStepGaussian

open MeasureTheory ProbabilityTheory Set Matrix
open DRSelection.GaussianDyadic DRSelection.Inference DRSelection.IntervalPaths
open scoped Topology ProbabilityTheory Matrix
noncomputable section
namespace DRSelection.JointScore

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z] {p q : ℕ}

/-- The three observations are selected below the threshold, selected above
it, and unselected. A first-step score depends only on selection and the
covariates; the second-step score is zero on the unselected observation. -/
noncomputable def firstCell (pr g : Z → ℝ) (x : Z × Fin 3) : ℝ :=
  if x.2 = 2 then -(g x.1)/(1-pr x.1) else g x.1/pr x.1

noncomputable def secondCell (pr joint c : Z → ℝ) (x : Z × Fin 3) : ℝ :=
  if x.2 = 0 then (joint x.1-pr x.1)*c x.1
  else if x.2 = 1 then joint x.1*c x.1 else 0

private theorem firstCell_meas {pr g : Z → ℝ} (hp : Measurable pr) (hg : Measurable g) :
    Measurable (firstCell pr g) := by
  unfold firstCell
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) <;> fun_prop

private theorem secondCell_meas {pr joint c : Z → ℝ} (hp : Measurable pr)
    (hj : Measurable joint) (hc : Measurable c) : Measurable (secondCell pr joint c) := by
  unfold secondCell
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
  · fun_prop
  · apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) <;> fun_prop

private theorem cell_moment (P : Measure W) (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel Z (Fin 3)) [IsMarkovKernel κ] (obs : W → Z × Fin 3) (mo : Measurable obs)
    (law : P.map obs = μ ⊗ₘ κ) {f : W → ℝ} (hf : Integrable f P) {g : Z × Fin 3 → ℝ}
    (mg : Measurable g) (agree : f =ᵐ[P] g ∘ obs) :
    Integrable g (μ ⊗ₘ κ) ∧ (∫ w, f w ∂P) = ∫ x, g x ∂(μ ⊗ₘ κ) := by
  rw [← law]
  refine ⟨(integrable_map_measure mg.aestronglyMeasurable mo.aemeasurable).2 (hf.congr agree),?_⟩
  rw [integral_map mo.aemeasurable mg.aestronglyMeasurable]
  exact integral_congr_ae agree

/-- Cell probabilities and score formulas determine both score means, the
first-stage information, and every cross-stage moment. Their marginal laws
at each threshold suffice: no independence between different thresholds is
required. The data law retains its actual joint dependence across thresholds. -/
theorem moments_of_selection_cells (P : Measure W) [IsProbabilityMeasure P]
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Interval → Kernel Z (Fin 3)) [∀ t, IsMarkovKernel (κ t)]
    (obs : Interval → W → Z × Fin 3) (mo : ∀ t, Measurable (obs t))
    (law : ∀ t, P.map (obs t) = μ ⊗ₘ κ t)
    (pr : Z → ℝ) (joint : Interval → Z → ℝ) (g : Fin p → Z → ℝ) (c : Fin q → Interval → Z → ℝ)
    (mp : Measurable pr) (mj : ∀ t, Measurable (joint t)) (mg : ∀ i, Measurable (g i))
    (mc : ∀ j t, Measurable (c j t))
    (masses : ∀ t, ∀ᵐ z ∂μ, (κ t z).real {0} = joint t z ∧ (κ t z).real {1} = pr z-joint t z ∧
                  (κ t z).real {2} = 1-pr z)
    (interior : ∀ᵐ z ∂μ, 0 < pr z ∧ pr z < 1)
    (u : Fin p → W → ℝ) (v : Fin q → Interval → W → ℝ)
    (lu : ∀ i, MemLp (u i) 2 P) (lv : ∀ j t, MemLp (v j t) 2 P)
    (first : ∀ i t, u i =ᵐ[P] firstCell pr (g i) ∘ obs t)
    (second : ∀ j t, v j t =ᵐ[P] secondCell pr (joint t) (c j t) ∘ obs t) :
    (∀ i, (∫ w, u i w ∂P) = 0) ∧ (∀ j t, (∫ w, v j t w ∂P) = 0) ∧
    (∀ i j, (∫ w, u i w*u j w ∂P) = ∫ z, g i z*g j z/(pr z*(1-pr z)) ∂μ) ∧
    (∀ i j t, (∫ w, u i w*v j t w ∂P) = 0) := by
  let a : Interval := ⟨0, by norm_num⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨hi,eq⟩ := cell_moment P μ (κ a) (obs a) (mo a) (law a) ((lu i).integrable (by norm_num))
      (firstCell_meas mp (mg i)) (first i a)
    rw [eq,integrate_three_cells μ (κ a) pr (joint a) (masses a) _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [interior] with z hz
    simp only [firstCell, Fin.reduceEq, if_false, if_true, Pi.zero_apply]
    field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne']
    ring
  · intro j t
    obtain ⟨hi,eq⟩ := cell_moment P μ (κ t) (obs t) (mo t) (law t) ((lv j t).integrable (by norm_num))
      (secondCell_meas mp (mj t) (mc j t)) (second j t)
    rw [eq,integrate_three_cells μ (κ t) pr (joint t) (masses t) _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    simp [secondCell]
    ring
  · intro i j
    have agree : (fun w => u i w*u j w) =ᵐ[P]
        (fun x => firstCell pr (g i) x * firstCell pr (g j) x) ∘ obs a :=
      (first i a).mul (first j a)
    obtain ⟨hi,eq⟩ := cell_moment P μ (κ a) (obs a) (mo a) (law a) ((lu i).integrable_mul (lu j))
      ((firstCell_meas mp (mg i)).mul (firstCell_meas mp (mg j))) agree
    exact eq.trans (joint_first_information μ (κ a) pr (joint a) (masses a) interior (g i) (g j) _
      (fun z => by simp [firstCell]) hi)
  · intro i j t
    have agree : (fun w => u i w*v j t w) =ᵐ[P]
        (fun x => firstCell pr (g i) x * secondCell pr (joint t) (c j t) x) ∘ obs t :=
      (first i t).mul (second j t)
    obtain ⟨hi,eq⟩ := cell_moment P μ (κ t) (obs t) (mo t) (law t) ((lu i).integrable_mul (lv j t))
      ((firstCell_meas mp (mg i)).mul (secondCell_meas mp (mj t) (mc j t))) agree
    exact eq.trans (joint_cross_score_zero μ (κ t) pr (joint t) (masses t)
      (fun z => g i z/pr z) (fun z => -(g i z)/(1-pr z)) (c j t) _ (fun z => by simp [firstCell,secondCell]) hi)

noncomputable def populationFirstHessian (μ : Measure Z) (pr : Z → ℝ) (g : Fin p → Z → ℝ) :
    Matrix (Fin p) (Fin p) ℝ := fun i j => -(∫ z, g i z*g j z/(pr z*(1-pr z)) ∂μ)

/-- The three-cell observation law yields the second-step Gaussian process
with the covariance in (D.22). Score information and both off-diagonal
blocks follow from the selection law. No cross-stage moment is an input. -/
theorem selection_secondStep_target (P : Measure W) [IsProbabilityMeasure P]
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Interval → Kernel Z (Fin 3)) [∀ t, IsMarkovKernel (κ t)]
    (obs : Interval → W → Z × Fin 3) (mo : ∀ t, Measurable (obs t))
    (law : ∀ t, P.map (obs t) = μ ⊗ₘ κ t)
    (pr : Z → ℝ) (joint : Interval → Z → ℝ) (g : Fin p → Z → ℝ) (c : Fin q → Interval → Z → ℝ)
    (mp : Measurable pr) (mj : ∀ t, Measurable (joint t)) (mg : ∀ i, Measurable (g i))
    (mc : ∀ j t, Measurable (c j t))
    (masses : ∀ t, ∀ᵐ z ∂μ, (κ t z).real {0} = joint t z ∧ (κ t z).real {1} = pr z-joint t z ∧
                  (κ t z).real {2} = 1-pr z)
    (interior : ∀ᵐ z ∂μ, 0 < pr z ∧ pr z < 1)
    (u : Fin p → W → ℝ) (v : Fin q → Interval → W → ℝ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i t, Measurable (v i t))
    (lu : ∀ i, MemLp (u i) 2 P) (lv : ∀ j t, MemLp (v j t) 2 P)
    (first : ∀ i t, u i =ᵐ[P] firstCell pr (g i) ∘ obs t)
    (second : ∀ j t, v j t =ᵐ[P] secondCell pr (joint t) (c j t) ∘ obs t)
    (rate : Fin q → ℝ) (inc : ∀ i (s t : Interval), (∫ z, (v i s z-v i t z)^2 ∂P) ≤ rate i*|s.val-t.val|)
    (K₁ : Matrix (Fin p) (Fin p) ℝ) (C : Fin q → Fin p → C(Interval,ℝ))
    (K : Fin q → Fin q → C(Interval,ℝ))
    (hInv : populationFirstHessian μ pr g*K₁ = 1)
    (hSym : K₁ᵀ = K₁) (symK : ∀ t, (pathMatrix K t)ᵀ = pathMatrix K t) :
    let B := secondStepCoefficients K₁ C K
    ∃ ν : ProbabilityMeasure (Fin (p+q) → C(Interval,ℝ)),
      IsTightMeasureSet {(ν : Measure (Fin (p+q) → C(Interval,ℝ)))} ∧
      GaussianKernelLaw ν (scoreKernel P (stackedScores u v)) ∧
      IsTightMeasureSet {(ν : Measure (Fin (p+q) → C(Interval,ℝ))).map (matrixPathMap B)} ∧
      GaussianKernelLaw ((ν : Measure (Fin (p+q) → C(Interval,ℝ))).map (matrixPathMap B))
        (secondStepKernel K₁ C K (rawSecondMoment P v)) := by
  obtain ⟨hm₁,hm₂,hI,hcross⟩ := moments_of_selection_cells P μ κ obs mo law pr joint g c mp mj mg mc
    masses interior u v lu lv first second
  exact twoStep_score_target P u v hu hv lu lv rate inc (populationFirstHessian μ pr g) K₁ C K
    hm₁ hm₂ (fun i j => by simpa only [populationFirstHessian,neg_neg] using hI i j)
    hcross hInv hSym symK

end DRSelection.JointScore
