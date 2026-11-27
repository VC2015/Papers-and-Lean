import GenericMLGaussian.VillageApproximation

/-! The conditional panel stores the outcome minus the fitted value at a
candidate coefficient. Translating back gives the ordinary weighted regression,
its fitted village residual scores, and the causal contrast. -/
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise
namespace GenericML.Village.Panel
open GenericML.MatrixStudentization GenericML.BlockSandwich
noncomputable section
variable {d m : ℕ} {B : ℝ}

/-- Fix the conditional design and an arbitrary candidate coefficient. The
conditional independence of the observed village outcome vectors is inherited
by their residuals, including when months within a village are dependent. -/
def fromResponses {g : ℕ} (hg : 0<g) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (x : Fin g → Fin m → E d)
    (y : Fin g → Ω → Fin m → ℝ) (b : E d) (my : ∀ i, Measurable (y i))
    (ind : iIndepFun y P) (hx : ∀ i t, ‖x i t‖ ≤ B)
    (i3 : ∀ i t, Integrable (fun w => |y i w t-inner ℝ (x i t) b|^3) P)
    (bound : ∀ i t, (∫ w, |y i w t-inner ℝ (x i t) b|^3 ∂P) ≤ B) : Panel d m B where
  Ω := Ω
  P := P
  g := g
  pos := hg
  x := x
  e := fun i w t => y i w t-inner ℝ (x i t) b
  mE := fun i => (my i).sub (measurable_const (a:=fun t => inner ℝ (x i t) b))
  indep := ind.comp (fun i a => a - fun t => inner ℝ (x i t) b)
    (fun _ => measurable_id.sub measurable_const)
  xBound := hx
  eInt := i3
  eBound := bound

variable (p : Panel d m B)
    (y : Fin p.g → p.Ω → Fin m → ℝ) (b : E d)
    (residual : ∀ i w t, p.e i w t = y i w t - inner ℝ (p.x i t) b)

/-- The observed regression uses the Gram of the fixed weighted regressors
and the cross products with the observed weighted outcomes. -/
def observedFit (w : p.Ω) : E d :=
  BlockFit.blockCoefficient p.K (fun i z => score (p.x i) (y i z)) w

include residual in
theorem observedFit_shift (reg : p.Q.det ≠ 0) (w : p.Ω) :
    p.observedFit y w - b = p.estimate w := by
  have each (i : Fin p.g) : p.S i w =
      score (p.x i) (y i w) - toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) b := by
    rw [← scoreSub]
    exact congrArg (score (p.x i)) (funext (residual i w))
  have inv : toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹ (toEuclideanCLM (𝕜:=ℝ) p.Q b) = b := by
    rw [show toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹ (toEuclideanCLM (𝕜:=ℝ) p.Q b) =
      toEuclideanCLM (𝕜:=ℝ) (p.Q⁻¹*p.Q) b by rw [map_mul]; rfl,
      Matrix.nonsing_inv_mul _ reg.isUnit,map_one]
    rfl
  have grams : (p.g:ℝ)⁻¹ • ∑ i, toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) b =
      toEuclideanCLM (𝕜:=ℝ) p.Q b := by
    rw [p.qSum]
    simp only [map_smul,map_sum,_root_.smul_apply,_root_.sum_apply]
  simp only [observedFit,BlockFit.blockCoefficient,p.gramEq,BlockFit.crossMean,estimate,each,
    sum_sub_distrib,smul_sub,grams,map_sub,inv]

include residual in
theorem observedResidualScore (reg : p.Q.det ≠ 0) (i : Fin p.g) (w : p.Ω) :
    p.U i w - toEuclideanCLM (𝕜:=ℝ) (p.K i w) (p.estimate w-p.shift) =
      score (p.x i) (fun t => y i w t - inner ℝ (p.x i t) (p.observedFit y w)) := by
  rw [p.fittedScores, ← p.observedFit_shift y b residual reg]
  apply congrArg (score (p.x i))
  funext t
  rw [residual,inner_sub_right]
  ring

def observedCovariance (w : p.Ω) : Mat d :=
  sandwich (p.Q,rawMeat (fun i z =>
    score (p.x i) (fun t => y i z t-inner ℝ (p.x i t) (p.observedFit y z))) w)

include residual in
theorem observedCovariance_eq (reg : p.Q.det ≠ 0) (w : p.Ω) :
    p.sampleV w = p.observedCovariance y w := by
  unfold sampleV observedCovariance fittedMeat
  simp_rw [p.observedResidualScore y b residual reg]

include residual in
/-- For the target contrast at the candidate coefficient this is precisely
the reported Student statistic, with the ordinary village sandwich. -/
theorem observedStatistic (reg : p.Q.det ≠ 0) (a : E d) {θ : ℝ} (target : inner ℝ a b = θ)
    (w : p.Ω) :
    p.statistic a w = (inner ℝ a (p.observedFit y w) - θ) /
      (scale a (p.observedCovariance y w)/Real.sqrt p.g) := by
  rw [p.statisticUnits,← p.observedFit_shift y b residual reg,inner_sub_right,target,
    p.observedCovariance_eq y b residual reg]

include residual in
/-- The population covariance in the village lemma uses the scores centered
at the conditional means of the weighted outcomes. -/
theorem observedCenteredMeat (hB : 0 ≤ B) :
    BlockScore.blockCov p.P p.U = popMeat p.P (fun i w => score (p.x i)
      (fun t => y i w t - ∫ z, y i z t ∂p.P)) := by
  have iy (i : Fin p.g) (t : Fin m) : Integrable (fun w => p.e i w t) p.P := by
    have meas : AEStronglyMeasurable (fun w => p.e i w t) p.P := ((measurable_pi_apply t).comp (p.mE i)).aestronglyMeasurable
    have lp : MemLp (fun w => p.e i w t) 3 p.P := by
      apply (integrable_norm_rpow_iff meas (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num)).mp
      simpa [Real.norm_eq_abs] using p.eInt i t
    exact lp.integrable (by norm_num)
  have mean (i : Fin p.g) (t : Fin m) :
      (∫ w, y i w t ∂p.P) = (∫ w, p.e i w t ∂p.P) + inner ℝ (p.x i t) b := by
    have eq (w : p.Ω) : y i w t = p.e i w t + inner ℝ (p.x i t) b := by rw [residual]; ring
    simp_rw [eq]
    rw [integral_add (iy i t) (integrable_const _)]
    simp
  have centered (i : Fin p.g) (w : p.Ω) : BlockScore.centered p.P p.S i w =
      score (p.x i) (fun t => y i w t - ∫ z, y i z t ∂p.P) := by
    change p.S i w - p.r i = _
    rw [p.rWithRows]
    change score (p.x i) (p.e i w) - _ = _
    simp only [score,← sum_sub_distrib, ← sub_smul]
    apply sum_congr rfl
    intro t _
    rw [mean, residual i w t]
    congr 1
    ring
  rw [p.covEq hB]
  ext j k
  simp only [BlockScore.blockCov,popMeat,popGram,outer,centered]

end
end GenericML.Village.Panel
