import GaussianTwoStepFit
import LikelihoodMatrix

open Filter MeasureTheory ProbabilityTheory Set
open DRSelection.GaussianDyadic DRSelection.Model DRSelection.ScoreIncrements
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.Fit
variable {d k : ℕ} {Z W : Type*}

private theorem predictor_shift (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (i : Fin 3) (θ ξ ψ : Vec d) (z : Vec k) (s : ℝ) :
    predictor A a i (ψ + s • (ξ-θ),z) =
      predictor A a i (ψ,z) + s * (predictor A a i (ξ,z) - predictor A a i (θ,z)) := by
  unfold predictor
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have eq : (∑ l, A i j l * (ψ + s • (ξ-θ)) l) =
      (∑ l, A i j l * ψ l) + s*((∑ l, A i j l * ξ l) - ∑ l, A i j l * θ l) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [eq]
  ring

private theorem selection_value_of_same (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ) (w : Z × W)
    (x x' : Vec d) (h : predictor A a 1 (x,reg w.1) = predictor A a 1 (x',reg w.1)) :
    observedEntry A a .selection [] reg D Y y x w = observedEntry A a .selection [] reg D Y y x' w := by
  classical
  by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
    simp [observedEntry,score,likelihoodEntry,parameterEntry,contribution,logProbability,probability,indices,h,hd,hy]

/-- If the two fitted selection predictors agree at this covariate vector,
every first-step score is constant on the line joining and extending the
two coefficient vectors. Its directional Hessian contribution is zero. -/
theorem selection_curvature_null (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ) (w : Z × W)
    (θ ξ u : Vec d) (eq : predictor A a 1 (ξ,reg w.1) = predictor A a 1 (θ,reg w.1)) :
    observedEntry A a .selection [ξ-θ,u] reg D Y y θ w = 0 := by
  let v := ξ-θ
  let f (dirs : List (Vec d)) (b : Vec d) := observedEntry A a .selection dirs reg D Y y b w
  have shift (b : Vec d) (s : ℝ) : f [] (b+s • v) = f [] b := by
    apply selection_value_of_same
    rw [predictor_shift,eq]
    ring
  have grad (s : ℝ) : f [u] (θ+s • v) = f [u] θ := by
    have hfun : (fun t : ℝ => f [] ((θ+s • v)+t • u)) = fun t => f [] (θ+t • u) := by
      funext t
      rw [add_right_comm]
      exact shift _ s
    have h₁ : HasDerivAt (fun t : ℝ => f [] ((θ+s • v)+t • u)) (f [u] (θ+s • v)) 0 := by
      simpa only [f,zero_smul,add_zero] using observation_entry_derivative A a .selection [] reg D Y y (θ+s • v) u w 0
    have h₂ : HasDerivAt (fun t : ℝ => f [] (θ+t • u)) (f [u] θ) 0 := by
      simpa only [f,zero_smul,add_zero] using observation_entry_derivative A a .selection [] reg D Y y θ u w 0
    exact (hfun ▸ h₁).unique h₂
  have der : HasDerivAt (fun s : ℝ => f [u] (θ+s • v)) (f [v,u] θ) 0 := by
    simpa only [f,zero_smul,add_zero] using observation_entry_derivative A a .selection [u] reg D Y y θ v w 0
  rw [show (fun s : ℝ => f [u] (θ+s • v)) = fun _ => f [u] θ from funext grad] at der
  exact der.unique (hasDerivAt_const _ _)

private theorem observation_expand (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (stage : Stage) (dirs : List (Vec d)) (reg : Z → Vec k) (D : Set W) (Y : W → ℝ) (y : ℝ)
    (θ v : Vec d) (w : Z × W) :
    observedEntry A a stage (v::dirs) reg D Y y θ w =
      ∑ j, v j * observedEntry A a stage (Pi.single j 1::dirs) reg D Y y θ w := by
  have expand : v = ∑ j, v j • (Pi.single j (1:ℝ) : Vec d) := by
    ext l
    simp [Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  have e (i : Fin 3) :
      likelihoodEntry A a stage (v::dirs) i (θ,reg w.1) =
      ∑ j, v j * likelihoodEntry A a stage ((Pi.single j 1)::dirs) i (θ,reg w.1) := by
    change fderiv ℝ _ θ v = _
    conv_lhs => rw [expand,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  classical
  by_cases hd : w.2 ∈ D <;> by_cases hy : Y w.2 ≤ y <;>
    simpa only [observedEntry,score,hd,hy,if_true,if_false] using e _

/-- Nonsingularity of the actual population first-step Hessian identifies
the coefficient from the selection predictor, even if covariates repeat or
the candidate lies on the boundary of the compact parameter set. -/
theorem selection_parameter_of_predictor [MeasurableSpace Z] [MeasurableSpace W]
    (P : Measure (Z × W)) [IsProbabilityMeasure P]
    (A : Fin 3 → Fin k → Fin d → ℝ) (a : Fin 3 → Fin k → ℝ)
    (reg : Z → Vec k) (mr : Measurable reg) (K : Set (Vec k)) (hK : IsCompact K) (support : ∀ z, reg z ∈ K)
    (D : Set W) (hD : MeasurableSet D) (Y : W → ℝ) (hY : Measurable Y) (t : Interval)
    (θ ξ : Vec d) (box : InBox θ)
    (nondeg : Matrix.det (fun i j => populationEntry P A a .selection [Pi.single j 1,Pi.single i 1] reg D Y t θ) ≠ 0)
    (eq : ∀ᵐ w ∂P, predictor A a 1 (ξ,reg w.1) = predictor A a 1 (θ,reg w.1)) : ξ = θ := by
  let v := ξ-θ
  let B : Matrix (Fin d) (Fin d) ℝ := fun i j => populationEntry P A a .selection [Pi.single j 1,Pi.single i 1] reg D Y t θ
  have hv : B.mulVec v = 0 := by
    funext i
    let h (j : Fin d) := observedEntry A a .selection [Pi.single j 1,Pi.single i 1] reg D Y t θ
    have hi (j : Fin d) : Integrable (fun w => v j * h j w) P :=
      (cell_integrable P D hD Y hY _ (regular_likelihood_entries A a .selection [Pi.single j 1,Pi.single i 1] reg mr K hK support) t θ box).const_mul _
    change (∑ j, B i j * v j) = 0
    calc _ = ∑ j, ∫ w, v j * h j w ∂P := by simp only [integral_const_mul,mul_comm]; rfl
         _ = ∫ w, ∑ j, v j * h j w ∂P := (integral_finset_sum _ (fun j _ => hi j)).symm
         _ = 0 := by
           apply integral_eq_zero_of_ae
           filter_upwards [eq] with w hw
           change (∑ j, v j * h j w) = 0
           rw [← observation_expand A a .selection [Pi.single i 1] reg D Y t θ v w]
           exact selection_curvature_null A a reg D Y t w θ ξ _ hw
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero nondeg hv)

end DRSelection.Fit
