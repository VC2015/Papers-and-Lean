import GridGaussianLaw
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
noncomputable section
namespace DRSelection.CLT

/-- One finite grid can contain score coordinates and covariate moments. -/
noncomputable def scaledGridSum {Ω : Type*} {k : ℕ} (X : ℕ → Ω → Fin k → ℝ)
    (n : ℕ) (ω : Ω) (j : Fin k) := (Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.val ω j

noncomputable def projection {k : ℕ} (t x : Fin k → ℝ) := ∑ j, t j*x j

theorem measurable_scaledGridSum {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (X : ℕ → Ω → Fin k → ℝ) (hx : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (scaledGridSum X n) := by
  refine measurable_pi_lambda _ fun j => measurable_const.mul ?_
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply j).comp (hx i.val)

theorem continuous_projection {k : ℕ} (t : Fin k → ℝ) : Continuous (projection t) := by
  unfold projection
  fun_prop

theorem projection_scaledGridSum {Ω : Type*} {k : ℕ} (t : Fin k → ℝ) (X : ℕ → Ω → Fin k → ℝ)
    (n : ℕ) (ω : Ω) :
    projection t (scaledGridSum X n ω) = (Real.sqrt n)⁻¹ * ∑ i : Fin n, projection t (X i ω) := by
  simp only [projection,scaledGridSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The characteristic function of a sum of independent observations factors
even when the one-observation distribution is discontinuous or degenerate. -/
theorem charFun_scaled_iid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (n : ℕ) (s : ℝ) :
    charFun (P.map (fun ω => s * ∑ i : Fin n, X i.val ω)) 1 = (charFun μ s)^n := by
  let W := fun w (i : Fin n) => X i.val w
  have hm : Measurable W := measurable_pi_lambda _ fun i => hX i.val
  have hind : iIndepFun (fun i : Fin n => X i.val) P := hi.precomp Fin.val_injective
  have hprod := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n => (hX i.val).aemeasurable)).mp hind
  simp_rw [hlaw] at hprod
  let S := fun x : Fin n → ℝ => s * ∑ i, x i
  have hS : Measurable S := by dsimp [S]; fun_prop
  have harg : P.map (fun ω => s * ∑ i : Fin n, X i.val ω) =
      (Measure.pi (fun _ : Fin n => μ)).map S := by
    change P.map (S ∘ W) = _
    rw [← Measure.map_map hS hm]
    congr 1
  let f := fun x : ℝ => Complex.exp ((s:ℂ) * x * Complex.I)
  rw [harg,charFun_apply_real,integral_map hS.aemeasurable]
  · calc
      _ = ∫ w, ∏ i : Fin n, f (w i) ∂Measure.pi (fun _ : Fin n => μ) := by
        apply integral_congr_ae
        filter_upwards with w
        simp only [f,S,Complex.ofReal_one,one_mul,← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.mul_sum,Finset.sum_mul]
      _ = ∏ _ : Fin n, ∫ x, f x ∂μ := by
        exact @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => ℝ)
          (fun _ x => f x) (fun _ => MeasureSpace.mk μ) (fun _ => (inferInstance : SigmaFinite μ))
      _ = _ := by simp [f,charFun_apply_real]
  · exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).aestronglyMeasurable

theorem grid_projected_cf {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin k → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ) (t : Fin k → ℝ) (n : ℕ) :
    charFun ((P.map (scaledGridSum X n)).map (projection t)) 1 =
      (charFun (μ.map (projection t)) (Real.sqrt n)⁻¹)^n := by
  have hm := (continuous_projection t).measurable
  have law (i) : P.map (projection t ∘ X i) = μ.map (projection t) := by
    rw [← Measure.map_map hm (hX i), hlaw i]
  letI : IsProbabilityMeasure (μ.map (projection t)) := isProbabilityMeasure_map hm.aemeasurable
  rw [Measure.map_map hm (measurable_scaledGridSum X hX n)]
  have eq : projection t ∘ scaledGridSum X n =
      fun ω => (Real.sqrt n)⁻¹ * ∑ i : Fin n, (projection t ∘ X i.val) ω :=
    funext (projection_scaledGridSum t X n)
  rw [eq]
  exact charFun_scaled_iid P _ _ (fun i => hm.comp (hX i)) (hi.comp _ (fun _ => hm)) law _ _

end DRSelection.CLT
