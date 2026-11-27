import GenericMLGaussian.VillagePanel
import GenericMLGaussian.BlockSandwich

/-! A regular village design is an instance of the heterogeneous-block lemma.
Its primitive discrepancies also control the drift of the fitted block scores. -/
open Finset MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal Topology Matrix.Norms.Elementwise GenericML.BlockSandwich
namespace GenericML.Village
open MatrixStudentization BlockSandwich
noncomputable section

def gramEnvelope (m : ℕ) (B : ℝ) := (m:ℝ) * B^2
def rowEnvelope (m : ℕ) (B : ℝ) :=
  max (gramEnvelope m B ^ (3/2:ℝ)) (4*((m:ℝ)^3*B^3*B+(gramEnvelope m B)^3))

theorem rowEnvelope_nonneg (m : ℕ) (B : ℝ) : 0 ≤ rowEnvelope m B :=
  (Real.rpow_nonneg (by unfold gramEnvelope; positivity) _).trans (le_max_left _ _)

private theorem avgBound {g : ℕ} (hg : 0 < g) (f : Fin g → ℝ) (B : ℝ) (hf : ∀ i, f i ≤ B) :
    (∑ i, f i)/(g:ℝ) ≤ B := by
  apply (div_le_iff₀ (by exact_mod_cast hg : 0 < (g:ℝ))).mpr
  simpa [mul_comm] using sum_le_sum (s:=Finset.univ) (fun i _ => hf i)

namespace Panel
variable {d m : ℕ} {B c : ℝ} (p : Panel d m B)
theorem gramMoment : (∑ i, ∫ w, opSize (p.K i w)^(3/2:ℝ) ∂p.P)/(p.g:ℝ) ≤ gramEnvelope m B ^(3/2:ℝ) := by
  apply avgBound p.pos
  intro i
  simp only [K,integral_const,probReal_univ,one_smul]
  exact Real.rpow_le_rpow (norm_nonneg _) (gramNorm (p.x i) (p.xBound i)) (by norm_num)

theorem qClass (lo : GaussianOLSMoments.lowerForm p.Q c) :
    p.Q ∈ conditioned d (1+ gramEnvelope m B ^(3/2:ℝ)) c :=
  popGram_conditioned p.pos p.P p.K (fun _ => by unfold K; exact integrable_const _) p.gramMoment
    (fun i => .of_forall fun w => (p.gramPos i w).isHermitian) lo

theorem scoreMoment_bound (hB : 0 ≤ B) (shiftBound : ‖p.shift‖ ≤ 1) :
    (∑ i, ∫ w, ‖p.U i w‖^3 ∂p.P)/(p.g:ℝ) ≤ 4*((m:ℝ)^3*B^3*B+(gramEnvelope m B)^3) := by
  apply avgBound p.pos
  intro i
  let H := gramEnvelope m B
  have hH : 0 ≤ H := by dsimp [H,gramEnvelope]; positivity
  have corr : ‖toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) p.shift‖ ≤ H := by
    exact ((toEuclideanCLM (𝕜:=ℝ) (gram (p.x i))).le_opNorm _).trans
      (by simpa only [mul_one,H,gramEnvelope] using mul_le_mul (gramNorm (p.x i) (p.xBound i)) shiftBound (norm_nonneg _) hH)
  have high (w : p.Ω) : ‖p.U i w‖^3 ≤ 4*(‖p.S i w‖^3+H^3) := by
    have small := (norm_sub_le (p.S i w) (toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) p.shift)).trans (add_le_add_right corr _)
    have big := add_pow_le (norm_nonneg (p.S i w)) hH 3
    norm_num at big
    exact (pow_le_pow_left₀ (norm_nonneg _) small 3).trans big
  have intS := (p.sLp hB i).1.integrable_norm_pow' (p:=3)
  have ins := integral_mono ((p.uLp hB i).integrable_norm_pow' (p:=3))
    ((intS.add (integrable_const (μ:=p.P) (H^3))).const_mul 4) high
  simp only [Pi.add_apply,integral_const_mul,integral_add intS (integrable_const _),integral_const,probReal_univ,one_smul] at ins
  linarith [(p.sLp hB i).2]

def toRow (hc : 0 < c) (hB : 0 ≤ B) (lowQ : GaussianOLSMoments.lowerForm p.Q c)
    (lowJ : GaussianOLSMoments.lowerForm (BlockScore.blockCov p.P p.S) c) (shiftBound : ‖p.shift‖ ≤ 1) :
    BlockPaper.Row d c (rowEnvelope m B) where
  Ω := p.Ω
  g := p.g
  pos := p.pos
  P := p.P
  K := p.K
  U := p.U
  delta := fun w => p.estimate w - p.shift
  mK := fun _ => measurable_const
  mU := p.uMeas
  indepK := fun i j _ => indepFun_const_left _ _
  indepU := (independentScores p.P p.x p.e p.indep).comp
    (fun i z => z-toEuclideanCLM (𝕜:=ℝ) (gram (p.x i)) p.shift) (fun _ => measurable_id.sub measurable_const)
  gramPSD := p.gramPos
  iK := fun _ => by unfold K; exact integrable_const _
  uLp := p.uLp hB
  gramMom := p.gramMoment.trans (le_max_left _ _)
  scoreMom := (p.scoreMoment_bound hB shiftBound).trans (le_max_right _ _)
  zero := p.zero hB (posDef_of_conditioned hc (p.qClass lowQ)).det_pos.ne'
  gramLower := lowQ
  covLower := p.covEq hB ▸ lowJ
  fit := p.fitNormal

theorem meanEnergy (hB : 0 ≤ B) {L : ℝ} (hinv : opSize p.Q⁻¹ ≤ L) :
    (∑ i, ‖BlockScore.meanScore p.P p.U i‖^2)/(p.g:ℝ) ≤ (2+2*(gramEnvelope m B)^2*L^2)*p.avgSq := by
  let H := gramEnvelope m B
  have hp : 0 < (p.g:ℝ) := by exact_mod_cast p.pos
  have hH : 0 ≤ H := by dsimp [H,gramEnvelope]; positivity
  have each (i : Fin p.g) : ‖BlockScore.meanScore p.P p.U i‖^2 ≤ 2*‖p.r i‖^2 + 2*H^2*‖p.shift‖^2 := by
    have corr := ((toEuclideanCLM (𝕜:=ℝ) (gram (p.x i))).le_opNorm p.shift).trans
      (mul_le_mul_of_nonneg_right (gramNorm (p.x i) (p.xBound i)) (norm_nonneg _))
    change ‖_‖ ≤ H * ‖p.shift‖ at corr
    rw [p.meanU hB]
    have b := (norm_sub_le (p.r i) _).trans (add_le_add_right corr _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) b 2
    nlinarith only [h2, sq_nonneg (‖p.r i‖-H*‖p.shift‖)]
  have h := div_le_div_of_nonneg_right (sum_le_sum (s:=Finset.univ) (fun i _ => each i)) hp.le
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_div,
    mul_div_assoc,mul_div_cancel_left₀ _ hp.ne'] at h
  change _ ≤ (2+2*H^2*L^2)*p.avgSq
  have hr := p.shiftSq hinv
  have ident : (p.g:ℝ)*(2*H^2*‖p.shift‖^2/(p.g:ℝ)) = 2*H^2*‖p.shift‖^2 := by field_simp
  unfold avgSq at *
  nlinarith only [h,ident,mul_le_mul_of_nonneg_left hr (sq_nonneg H)]

theorem driftBound (hB : 0 ≤ B) {L k : ℝ} (hk : 0 ≤ k) (op : ∀ A : Mat d, opSize A ≤ k*‖A‖)
    (hinv : opSize p.Q⁻¹ ≤ L) :
    opSize (BlockScore.drift p.P p.U) ≤ k*(2+2*(gramEnvelope m B)^2*L^2)*p.avgSq := by
  let D := BlockScore.drift p.P p.U
  let e := (∑ i, ‖BlockScore.meanScore p.P p.U i‖^2)/(p.g:ℝ)
  have eg : 0 ≤ e := by dsimp [e]; positivity
  have entry (i j : Fin d) : |D i j| ≤ e := by
    change |(∑ v, BlockScore.meanScore p.P p.U v i * BlockScore.meanScore p.P p.U v j)/(p.g:ℝ)| ≤ _
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg p.g : (0:ℝ) ≤ p.g)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v _
    rw [abs_mul,sq]
    exact mul_le_mul (coord_le _ i) (coord_le _ j) (abs_nonneg _) (norm_nonneg _)
  have mat : ‖D‖ ≤ e := (pi_norm_le_iff_of_nonneg eg).mpr fun i => (pi_norm_le_iff_of_nonneg eg).mpr fun j => entry i j
  have h := (op D).trans (mul_le_mul_of_nonneg_left (mat.trans (p.meanEnergy hB hinv)) hk)
  simpa only [mul_assoc] using h

end Panel
end
end GenericML.Village
