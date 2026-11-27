import GenericMLGaussian.VillageDesign
import GenericMLGaussian.BlockModel
import GenericMLGaussian.BlockScoreMoments

/-! From the primitive month-level observations to the conditional village row.
The outcome variable below is the observed weighted response minus the fitted
value at the candidate coefficient. Thus zero in these coordinates is the
candidate coefficient whose contrast defines the causal target. -/
open Finset MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.Village
open MatrixStudentization BlockSandwich
noncomputable section
universe u
structure Panel (d m : ℕ) (B : ℝ) where
  Ω : Type u
  [ms : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  g : ℕ
  pos : 0 < g
  x : Fin g → Fin m → E d
  e : Fin g → Ω → Fin m → ℝ
  mE : ∀ v, Measurable (e v)
  indep : iIndepFun e P
  xBound : ∀ v t, ‖x v t‖ ≤ B
  eInt : ∀ v t, Integrable (fun w => |e v w t|^3) P
  eBound : ∀ v t, (∫ w, |e v w t|^3 ∂P) ≤ B
attribute [instance] Panel.ms Panel.prob
namespace Panel
variable {d m : ℕ} {B : ℝ} (p : Panel d m B)

def K (i : Fin p.g) (_ : p.Ω) := gram (p.x i)
def S (i : Fin p.g) (w : p.Ω) := score (p.x i) (p.e i w)
def r (i : Fin p.g) := ∫ w, p.S i w ∂p.P
def rbar := (p.g:ℝ)⁻¹ • ∑ i,p.r i
def avgSq := (∑ i, ‖p.r i‖^2)/(p.g:ℝ)
def Q := popGram p.P p.K
def shift := toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹ p.rbar
def U (i : Fin p.g) (w : p.Ω) := p.S i w - toEuclideanCLM (𝕜:=ℝ) (p.K i w) p.shift
def estimate (w : p.Ω) := toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹ ((p.g:ℝ)⁻¹ • ∑ i,p.S i w)

theorem sm (i : Fin p.g) : Measurable (p.S i) := (continuous_score _).measurable.comp (p.mE i)
theorem uMeas (i : Fin p.g) : Measurable (p.U i) := by
  unfold U K
  exact (p.sm i).sub measurable_const

theorem sLp (hB : 0 ≤ B) (i : Fin p.g) :
    MemLp (p.S i) 3 p.P ∧ (∫ w, ‖p.S i w‖^3 ∂p.P) ≤ (m:ℝ)^3*B^3*B := by
  obtain ⟨integ,bound⟩ := scoreMoment p.P (p.x i) (p.e i) hB (p.xBound i) (p.mE i) (p.eInt i) (p.eBound i)
  refine ⟨?_,bound⟩
  apply (integrable_norm_rpow_iff (p.sm i).aestronglyMeasurable (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  simpa [S] using integ

theorem uLp (hB : 0 ≤ B) (i : Fin p.g) : MemLp (p.U i) 3 p.P := by
  unfold U K
  exact (p.sLp hB i).1.sub (memLp_const _)

theorem gramPos (i : Fin p.g) (w : p.Ω) : (p.K i w).PosSemidef := by
  unfold K gram
  apply Matrix.posSemidef_sum
  intro t _
  simpa using Matrix.posSemidef_vecMulVec_self_star (p.x i t : Fin d → ℝ)

theorem gramEq (w : p.Ω) : empGram p.K w = p.Q := by ext i j; simp [empGram,Q,popGram,K]

theorem qSum : p.Q = (p.g:ℝ)⁻¹ • ∑ i,gram (p.x i) := by
  ext i j
  simp [Q,popGram,K,Matrix.smul_apply,div_eq_inv_mul,Matrix.sum_apply]

theorem qsumAction (v : E d) (hpq : p.Q.det ≠ 0) :
    ∑ i, toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) (toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹ v) =
      (p.g:ℝ) • v := by
  have gp : (p.g:ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
  have sumQ : ∑ i, gram (p.x i) = (p.g:ℝ) • p.Q := by rw [p.qSum,smul_smul,mul_inv_cancel₀ gp,one_smul]
  rw [← ContinuousLinearMap.sum_apply, ← map_sum, sumQ,map_smul,ContinuousLinearMap.smul_apply]
  congr 1
  change (toEuclideanCLM (𝕜:=ℝ) p.Q * toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹) v = _
  rw [← map_mul,Matrix.mul_nonsing_inv _ hpq.isUnit,map_one]
  rfl

theorem meanU (hB : 0 ≤ B) (i : Fin p.g) :
    BlockScore.meanScore p.P p.U i = p.r i - toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) p.shift := by
  unfold BlockScore.meanScore U K r
  rw [integral_sub ((p.sLp hB i).1.integrable (by norm_num)) (integrable_const _)]
  simp

theorem zero (hB : 0 ≤ B) (hpq : p.Q.det ≠ 0) : ∑ i, BlockScore.meanScore p.P p.U i = 0 := by
  simp_rw [p.meanU hB]
  rw [sum_sub_distrib,shift,p.qsumAction _ hpq,rbar,smul_smul,mul_inv_cancel₀ (by exact_mod_cast p.pos.ne'),one_smul,sub_self]

theorem covEq (hB : 0 ≤ B) : BlockScore.blockCov p.P p.U = BlockScore.blockCov p.P p.S := by
  have eq (i : Fin p.g) (w : p.Ω) : BlockScore.centered p.P p.U i w = BlockScore.centered p.P p.S i w := by
    unfold BlockScore.centered
    rw [p.meanU hB i]
    change p.S i w - _ - (p.r i - _) = p.S i w - p.r i
    unfold K
    abel
  unfold BlockScore.blockCov
  simp_rw [eq]

theorem fitNormal (w : p.Ω) (hq : (empGram p.K w).det ≠ 0) :
    Real.sqrt p.g • (p.estimate w - p.shift) =
      toEuclideanCLM (𝕜:=ℝ) (empGram p.K w)⁻¹ (BlockScore.normalizedSum p.U w) := by
  rw [p.gramEq] at hq ⊢
  apply BlockFit.sampleFitIdentity _ _ _ _ _ hq
  rw [show (∑ i, p.U i w) = (∑ i, p.S i w) - (p.g:ℝ) • p.rbar by
    simp only [U,K,shift,sum_sub_distrib,p.qsumAction _ hq]]
  rw [smul_sub,smul_smul,inv_mul_cancel₀ (by exact_mod_cast p.pos.ne'),one_smul]
  congr 1
  change _ = (toEuclideanCLM (𝕜:=ℝ) p.Q * toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹) p.rbar
  rw [← map_mul,Matrix.mul_nonsing_inv _ hq.isUnit,map_one]
  rfl

/-- The candidate-to-projection shift is small when the squared village
conditional means average to zero. -/
theorem rbarSq : ‖p.rbar‖ ^ 2 ≤ p.avgSq := by
  have hp : 0 < (p.g:ℝ) := by exact_mod_cast p.pos
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f:=fun i => ‖p.r i‖) (p:=(2:ℝ)) (by norm_num) (fun i _ => norm_nonneg _)
  norm_num at h
  have b := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ (fun i : Fin p.g => p.r i)) 2).trans h
  rw [rbar,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow,inv_pow,avgSq,← div_eq_inv_mul]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right b hp.le]

theorem shiftSq {L : ℝ} (invB : opSize p.Q⁻¹ ≤ L) : ‖p.shift‖^2 ≤ L^2*p.avgSq := by
  have h := ((toEuclideanCLM (𝕜:=ℝ) p.Q⁻¹).le_opNorm p.rbar).trans (mul_le_mul_of_nonneg_right invB (norm_nonneg _))
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left p.rbarSq (sq_nonneg _))

theorem rWithRows (i : Fin p.g) : p.r i = score (p.x i) (fun t => ∫ w, p.e i w t ∂p.P) := by
  apply meanScore
  intro t
  have meas : AEStronglyMeasurable (fun w => p.e i w t) p.P := ((measurable_pi_apply t).comp (p.mE i)).aestronglyMeasurable
  have lp : MemLp (fun w => p.e i w t) 3 p.P := by
    apply (integrable_norm_rpow_iff meas (by norm_num : (3:ℝ≥0∞) ≠ 0) (by norm_num)).mp
    simpa [Real.norm_eq_abs] using p.eInt i t
  exact lp.integrable (by norm_num)

end Panel
end
end GenericML.Village
