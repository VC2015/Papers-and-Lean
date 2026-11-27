import SquareIntegrableGridCLT
import GridCovarianceConsistency

open MeasureTheory ProbabilityTheory Filter
open DRSelection.Inference DRSelection.Inference.GridConsistency DRSelection.Bootstrap
open scoped Topology
noncomputable section
namespace DRSelection.CLT

/-- Sampling and feasible multiplier inference on one grid have the same
Gaussian law. Coordinates may include both estimating equations and centered
covariate moments. A fitted contribution may depend on the whole data set. -/
theorem iid_and_fitted_grid_limit {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Fin k → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = μ)
    (hlp : ∀ j : Fin k, MemLp (fun x : Fin k → ℝ => x j) 2 μ)
    (hzero : ∀ j, (∫ x, x j ∂μ) = 0)
    (f : (n : ℕ) → Ω → Fin k → Fin n → ℝ) (mf : ∀ n j i, Measurable (fun d => f n d j i))
    (fit : TendstoInMeasure P (fun n d => meanSqError (f n d)
      (fun j (i : Fin n) => X i.val d j)) atTop 0)
    {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] (Q : ∀ n, Measure (E n))
    [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → E n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hind : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1) :
    Tendsto (scaledGridLaw P X hX) atTop (𝓝 (populationGaussian μ hlp)) ∧
    VanishesInOuterProbability (fun _ => P) (fun n d => lawGap (Q n)
      (fun v j => Real.sqrt n * increment (fun i => w n i v - (n:ℝ)⁻¹ * ∑ l, w n l v) (f n d j))
      (populationGaussian μ hlp : Measure _)) := by
  refine ⟨iid_grid_clt P μ X hX hi hlaw hlp hzero, ?_⟩
  have hsame (i) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable,(hX 0).aemeasurable,(hlaw i).trans (hlaw 0).symm⟩
  have hbase : IdentDistrib (X 0) id P μ :=
    ⟨(hX 0).aemeasurable,aemeasurable_id,by rw [hlaw,Measure.map_id]⟩
  let ψ := fun (j : Fin k) (x : Fin k → ℝ) => x j
  obtain ⟨hV, hboot⟩ := iid_fitted_grid_multiplier_limit P μ X (fun _ _ hij => hi.indepFun hij)
    hsame hbase ψ (fun j => measurable_pi_apply j) hlp f mf fit Q w hw hind hN
  have hc : popCov μ ψ = gridMoment μ := by
    funext j l
    simp [popCov,gridMoment,ψ,hzero]
  have hs : (⟨_,hV⟩ : GridPSD k) = ⟨_,gridMoment_psd μ hlp⟩ := Subtype.ext hc
  have he := congrArg (fun C : GridPSD k => gridGaussianLaw C.property.sqrt) hs
  change gridGaussianLaw hV.sqrt = (populationGaussian μ hlp : Measure _) at he
  simp_rw [he] at hboot
  exact hboot

end DRSelection.CLT
