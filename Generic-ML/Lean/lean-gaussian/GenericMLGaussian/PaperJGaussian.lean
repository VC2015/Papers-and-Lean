import GenericMLGaussian.PaperJBounds
import GenericMLGaussian.BlockRegularMoments

/-! Passing from the independent block scores to the estimated coefficient.
Uniform concentration of the required sample matrices suffices for both
choices of studentization. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.BlockPaper
open MatrixStudentization BlockSandwich
noncomputable section
universe u
variable {d : ℕ} {c C : ℝ}
local instance {j : ℕ} : Convexity.ConvexSpace ℝ (BlockScore.E j) := Convexity.ConvexSpace.ofModule

private theorem perturbRows (b : Bool) (hc : 0<c) (hC : 0≤C)
    (pair : ∀ e p : ℝ, 0<e → 0<p → ∀ᶠ r in regularRows.{u} d c C b,
      r.P.real {ω | e ≤ dist r.popPair (pairFor r b ω)} ≤ p)
    (e p : ℝ) (he : 0<e) (hp : 0<p) :
    ∀ᶠ r in regularRows.{u} d c C b, r.P.real {ω | e ≤ dist
      (BlockScore.white r.popPair.1 r.popPair.2 (BlockScore.normalizedSum r.U ω))
      (r.statistic b ω)} ≤ p := by
  have hp2 : 0<p/2 := by positivity
  obtain ⟨H,hH,tail⟩ := scoreTight.{u} (d:=d) (c:=c) (C:=C) (p/2) hp2
  obtain ⟨s,hs,pert⟩ := BlockFit.studentizedTail d (1+8*C) c hc b e H he hH
  filter_upwards [pair s (p/2) hs hp2] with r near
  have psd (ω : r.Ω) : (pairFor r b ω).2.PosSemidef := by
    cases b with
    | false => exact (posDef_of_conditioned hc (rowConditioned r hC).2).posSemidef
    | true => exact BlockFit.fittedMeatPSD r.K r.U r.delta ω
  have h := pert r.popPair (rowConditioned r hC) r.P (pairFor r b)
    (BlockScore.normalizedSum r.U) r.delta r.g psd r.fit
  simp only [pairStatistic] at h
  exact h.trans ((add_le_add near (tail r)).trans_eq (by ring))

/-- A convex Gaussian boundary bound transfers the uniform score approximation
to the estimator. The score bound and perturbation may be dependent. -/
theorem gaussianFromPair (b : Bool) (hd : 0<d) (hc : 0<c) (hC : 0≤C)
    (pair : ∀ e p : ℝ, 0<e → 0<p → ∀ᶠ r in regularRows.{u} d c C b,
      r.P.real {ω | e ≤ dist r.popPair (pairFor r b ω)} ≤ p)
    (e : ℝ) (he : 0<e) :
    ∀ᶠ r in regularRows.{u} d c C b, ∀ A : Set (BlockScore.E d), MeasurableSet A →
      Convexity.IsConvexSet ℝ A →
      |r.P.real ((r.statistic b) ⁻¹' A) - (stdGaussian _).real A| ≤ e := by
  let B := ballGaussianPerimeterConstant d
  let s := (e/3)/(|B|+1)
  have h3 : 0<e/3 := by positivity
  have hs : 0<s := div_pos h3 (by positivity)
  have bound : B*s ≤ e/3 := by
    have eq : s*(|B|+1) = e/3 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) hs.le]
  filter_upwards [gaussianScoreRows (c:=c) (C:=C) hd hc b (e/3) h3,
    perturbRows b hc hC pair s (e/3) hs h3] with r score small
  intro A hm hcv
  have p := GaussianOLS.perturbConvexGaussian r.P
    (fun ω => BlockScore.white r.popPair.1 r.popPair.2 (BlockScore.normalizedSum r.U ω))
    (r.statistic b) (e/3) score s hs A hm hcv
  change ballGaussianPerimeterConstant d * s ≤ e/3 at bound
  linarith

end
end GenericML.BlockPaper
