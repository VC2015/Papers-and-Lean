import GenericMLGaussian.VillageMeasuredFit
import GenericMLGaussian.PaperJDesign

/-! The village regression after conditioning on the observed training and
design. Each village has at most m evaluation months, with omitted months
padded by zero-weight rows. -/
open Finset MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped ENNReal Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.Village
open MatrixStudentization BlockSandwich BlockPaper
noncomputable section
universe u v w

structure Observations (d m g : ℕ) (Ω : Type*) where
  x : Fin g → Fin m → E d
  y : Fin g → Ω → Fin m → ℝ
  candidate : E d
  target : ℝ

namespace Observations
variable {d m g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (W : Observations d m g Ω)

def gramAt (i : Fin g) (_ : Ω) := gram (W.x i)
def crossAt (i : Fin g) (z : Ω) := score (W.x i) (W.y i z)
def q := (g:ℝ)⁻¹ • ∑ i, gram (W.x i)
def coefficient := BlockFit.blockCoefficient W.gramAt W.crossAt
def sandwichAt (z : Ω) := sandwich (empGram W.gramAt z,
  rawMeat (fun i w => score (W.x i) (fun t => W.y i w t-inner ℝ (W.x i t) (W.coefficient w))) z)
def standardError (a : E d) (z : Ω) := scale a (W.sandwichAt z) / Real.sqrt g
def statistic (a : E d) (z : Ω) := (inner ℝ a (W.coefficient z) - W.target)/W.standardError a z

def meanScore (P : Measure Ω) (i : Fin g) :=
  score (W.x i) (fun t => (∫ z, W.y i z t ∂P)-inner ℝ (W.x i t) W.candidate)
def avgSq (P : Measure Ω) := (∑ i, ‖W.meanScore P i‖^2)/(g:ℝ)
def bias (P : Measure Ω) (a : E d) := Real.sqrt g * inner ℝ a
  (toEuclideanCLM (𝕜:=ℝ) W.q⁻¹ ((g:ℝ)⁻¹ • ∑ i, W.meanScore P i))
def omega (P : Measure Ω) := popMeat P (fun i z => score (W.x i)
  (fun t => W.y i z t-∫ w, W.y i w t ∂P))

/-- These are the month-level bounds, conditional independence of the
observed village outcome vectors, causal centering of the candidate and
population eigenvalue assumptions of Proposition J.1. -/
structure Regular (P : Measure Ω) (a : E d) (c B : ℝ) : Prop where
  pos : 0<g
  measY : ∀ i, Measurable (W.y i)
  indep : iIndepFun W.y P
  xBound : ∀ i t, ‖W.x i t‖ ≤ B
  int3 : ∀ i t, Integrable (fun z => |W.y i z t-inner ℝ (W.x i t) W.candidate|^3) P
  moment3 : ∀ i t, (∫ z, |W.y i z t-inner ℝ (W.x i t) W.candidate|^3 ∂P) ≤ B
  target : inner ℝ a W.candidate = W.target
  gramLower : GaussianOLSMoments.lowerForm W.q c
  covLower : GaussianOLSMoments.lowerForm (W.omega P) c

def panel {P : Measure Ω} [IsProbabilityMeasure P] {a : E d} {c B : ℝ}
    (reg : W.Regular P a c B) : Panel d m B :=
  Panel.fromResponses reg.pos P W.x W.y W.candidate reg.measY reg.indep reg.xBound reg.int3 reg.moment3

theorem identify {P : Measure Ω} [IsProbabilityMeasure P] {a : E d} {c B : ℝ}
    (reg : W.Regular P a c B) (hc : 0<c) (hB : 0≤B) :
    let p := W.panel reg
    GaussianOLSMoments.lowerForm p.Q c ∧ GaussianOLSMoments.lowerForm (BlockScore.blockCov p.P p.S) c ∧
      p.avgSq = W.avgSq P ∧ p.bias a = W.bias P a ∧ ∀ w, W.statistic a w = p.statistic a w := by
  let p := W.panel reg
  have eqQ : p.Q = W.q := p.qSum
  have lQ : GaussianOLSMoments.lowerForm p.Q c := eqQ ▸ reg.gramLower
  have hQ := (posDef_of_conditioned hc (p.qClass lQ)).det_pos.ne'
  have rmean (i : Fin g) : p.r i = W.meanScore P i := by
    rw [p.rWithRows]
    apply congrArg (score (W.x i))
    funext t
    let e := fun z => W.y i z t-inner ℝ (W.x i t) W.candidate
    have me : AEStronglyMeasurable e P :=
      (((measurable_pi_apply t).comp (reg.measY i)).sub measurable_const).aestronglyMeasurable
    have lp : MemLp e 3 P := by
      apply (integrable_norm_rpow_iff me (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num)).mp
      simpa [Real.norm_eq_abs,e] using reg.int3 i t
    have iy : Integrable (fun z => W.y i z t) P := by
      have eq (z : Ω) : W.y i z t = e z + inner ℝ (W.x i t) W.candidate := by dsimp [e]; ring
      simp only [eq]
      exact (lp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 3)).add
        (integrable_const (inner ℝ (W.x i t) W.candidate))
    change (∫ z, W.y i z t-inner ℝ (W.x i t) W.candidate ∂P) = _
    rw [integral_sub iy (integrable_const _)]
    simp
  have om : BlockScore.blockCov p.P p.S = W.omega P := by
    rw [← p.covEq hB]
    exact p.observedCenteredMeat W.y W.candidate (fun _ _ _ => rfl) hB
  refine ⟨lQ,om ▸ reg.covLower,?_,?_,?_⟩
  · change (∑ i, ‖p.r i‖^2)/(g:ℝ) = _
    simp only [rmean,avgSq]
    rfl
  · change Real.sqrt g * inner ℝ a
        (toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹ ((g:ℝ)⁻¹ • ∑ i, p.r i)) = _
    simp only [rmean,eqQ,bias]
    rfl
  · intro z
    have st := p.observedStatistic W.y W.candidate (fun _ _ _ => rfl) hQ a reg.target z
    rw [st]
    change (inner ℝ a (W.coefficient z)-W.target)/(scale a (W.sandwichAt z)/Real.sqrt g) =
      (inner ℝ a (W.coefficient z)-W.target)/(scale a (p.observedCovariance W.y z)/Real.sqrt g)
    congr 3
    change sandwich (empGram p.K z,_) = sandwich (p.Q,_)
    rw [p.gramEq]
    rfl

end Observations

structure ObservedStudy {ι : Type u} {l : Filter ι} (s : Design.{u,v,w} ι l)
    (d m : ℕ) (c B : ℝ) (a : E d) where
  data : ∀ i (h : s.H i), Observations d m (s.g i h) (s.X i)
  regular : ∀ i h, h ∈ s.reg i → (data i h).Regular (s.κ i h) a c B
end
end GenericML.Village
