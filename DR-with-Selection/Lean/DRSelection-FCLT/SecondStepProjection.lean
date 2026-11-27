import CellEquationDraw
import GaussianHessianSymmetry
import HadamardBootstrap

/-! Projecting the common sampling and multiplier law onto the outcome
coordinates preserves both convergence statements. Its Gaussian covariance
is the corresponding row block of the full sandwich. -/
open Set Matrix MeasureTheory Filter
open DRSelection.TwoStep DRSelection.JointScore DRSelection.JointBootstrap
open DRSelection.IntervalPaths DRSelection.GaussianDyadic DRSelection.VectorIntervalGrid
open DRSelection.HadamardDelta DRSelection.Bootstrap
open scoped Topology BoundedContinuousFunction Matrix
noncomputable section
namespace DRSelection.Model
variable {r q : ℕ}

/-- A linear image of the common law has both its ordinary outer weak limit
and its feasible conditional bounded-Lipschitz limit. -/
theorem common_linear_image {O : Type*} [MeasurableSpace O] (μ : Measure O) [IsProbabilityMeasure μ]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (T : ℕ → O → Fin r → Path) (B : ∀ n, O → V n → Fin r → Path) (γ : Measure (Fin r → Path))
    [IsProbabilityMeasure γ] (h : CommonEquationLaw μ Q T B γ) (L : (Fin r → Path) →L[ℝ] (Fin q → Path)) :
    CommonEquationLaw μ Q (fun n o => L (T n o)) (fun n o v => L (B n o v)) (γ.map L) := by
  constructor
  · intro g
    rw [integral_map L.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    exact h.ordinary (g.compContinuous ⟨L,L.continuous⟩)
  · intro ε hε
    have hC : 0 < 1+‖L‖ := by positivity
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (h.multiplier _ (div_pos hε hC))
    intro n
    apply measureReal_mono (μ:=μ) _ (measure_ne_top _ _)
    intro o ho
    apply (div_lt_iff₀ hC).mpr
    simpa [mul_comm] using lt_of_lt_of_le ho (lawGap_linear (Q n) (B n o) γ L)

theorem projected_common_law {O : Type*} [MeasurableSpace O] (μ : Measure O) [IsProbabilityMeasure μ]
    {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)]
    (T : ℕ → O → Fin (r+q) → Path) (B : ∀ n, O → V n → Fin (r+q) → Path)
    (Λ : Measure (Fin (r+q) → C(Interval,ℝ))) [IsProbabilityMeasure Λ]
    (h : CommonEquationLaw μ Q T B (Λ.map (vectorEmbed (r+q)))) :
    CommonEquationLaw μ Q (fun n o => secondBlock (a:=r) (b:=q) (T n o))
      (fun n o v => secondBlock (a:=r) (b:=q) (B n o v))
      ((Λ.map (secondBlock (a:=r) (b:=q) (A:=C(Interval,ℝ)))).map (vectorEmbed q)) := by
  let L := secondBlock (a:=r) (b:=q) (A:=Path)
  let l := secondBlock (a:=r) (b:=q) (A:=C(Interval,ℝ))
  have m := (vectorEmbed_continuous (r+q)).measurable
  letI : IsProbabilityMeasure (Λ.map (vectorEmbed (r+q))) := isProbabilityMeasure_map m.aemeasurable
  have eq : (Λ.map l).map (vectorEmbed q) = (Λ.map (vectorEmbed (r+q))).map L := by
    rw [Measure.map_map (vectorEmbed_continuous q).measurable l.continuous.measurable,Measure.map_map L.continuous.measurable m]
    rfl
  rw [eq]
  exact common_linear_image μ Q T B _ h L

theorem lower_kernel_law (Λ : Measure (Fin (r+q) → C(Interval,ℝ)))
    (Γ : Interval → Interval → Matrix (Fin (r+q)) (Fin (r+q)) ℝ) (h : GaussianKernelLaw Λ Γ) :
    GaussianKernelLaw (Λ.map (secondBlock (a:=r) (b:=q) (A:=C(Interval,ℝ))))
      (fun t u => (Γ t u).submatrix (Fin.natAdd r) (Fin.natAdd r)) := by
  intro n a t
  obtain ⟨hp,he⟩ := h n (fun j => Fin.natAdd r (a j)) t
  refine ⟨hp,?_⟩
  have hm : Measurable (fun (z : Fin q → C(Interval,ℝ)) j => z (a j) (t j)) :=
    measurable_pi_lambda _ fun j => (continuous_eval_const _).measurable.comp (measurable_pi_apply _)
  rw [Measure.map_map hm secondBlock.continuous.measurable]
  exact he

/-- The projected Gaussian law has covariance (D.22) after substitution of
the actual two Hessian inverses, the cross-Jacobian and the outcome score
second moments. -/
theorem lower_sandwich_D22 (Λ : Measure (Fin (r+q) → C(Interval,ℝ)))
    (H : Fin (r+q) → Fin (r+q) → C(Interval,ℝ)) (hH : ∀ t, (pathMatrix H t).det ≠ 0)
    (U : Matrix (Fin r) (Fin r) ℝ) (C : Fin q → Fin r → C(Interval,ℝ))
    (V : Fin q → Fin q → C(Interval,ℝ)) (M : Interval → Interval → Matrix (Fin q) (Fin q) ℝ)
    (hU : U.det ≠ 0) (hV : ∀ t, (pathMatrix V t).det ≠ 0) (symU : Uᵀ = U)
    (symV : ∀ t, (pathMatrix V t)ᵀ = pathMatrix V t)
    (decomp : ∀ t, pathMatrix H t = lowerChart U (pathMatrix C t) (pathMatrix V t))
    (law : GaussianKernelLaw Λ (sandwichKernel (-(inversePathField H hH)) (twoStepRawKernel U M))) :
    GaussianKernelLaw (Λ.map (secondBlock (a:=r) (b:=q) (A:=C(Interval,ℝ))))
      (secondStepKernel U⁻¹ C (inversePathField V hV) M) := by
  let G := secondStepCoefficients U⁻¹ C (inversePathField V hV)
  have row (t : Interval) (i : Fin q) (j : Fin (r+q)) :
      (-(inversePathField H hH)) (Fin.natAdd r i) j t = G i j t := by
    change -((pathMatrix H t)⁻¹ (Fin.natAdd r i) j) = pathMatrix (secondStepCoefficients _ _ _) t i j
    rw [secondStepCoefficients_matrix,decomp,inv_lowerChart _ _ _ hU (hV t),pathMatrix_inversePathField]
    change -(inverseBlock U⁻¹ (pathMatrix C t) (pathMatrix V t)⁻¹ (finSumFinEquiv.symm (Fin.natAdd r i)) (finSumFinEquiv.symm j)) =
      -(inverseBlock U⁻¹ (pathMatrix C t) (pathMatrix V t)⁻¹ (.inr i) (finSumFinEquiv.symm j))
    simp
  have equality (t u : Interval) :
      ((sandwichKernel (-(inversePathField H hH)) (twoStepRawKernel U M) t u).submatrix (Fin.natAdd r) (Fin.natAdd r)) =
        sandwichKernel G (twoStepRawKernel U M) t u := by
    ext i j
    simp only [sandwichKernel,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,pathMatrix,row]
  have h := lower_kernel_law Λ _ law
  simp_rw [equality] at h
  have sym : U⁻¹ᵀ = U⁻¹ := by rw [Matrix.transpose_nonsing_inv,symU]
  rw [←secondStepKernel_eq U U⁻¹ C (inversePathField V hV) M
    (Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU)) sym (inversePathField_symmetric V hV symV)]
  exact h

end DRSelection.Model
