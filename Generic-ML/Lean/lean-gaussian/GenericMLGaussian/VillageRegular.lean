import GenericMLGaussian.VillageApproximation
import GenericMLGaussian.PaperJRegular

/-! Uniform normal approximation of the reported village contrast on a regular
realization of the design. The only small design inputs are the contrast
centering error and the average squared village conditional means. -/
open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace GenericML.Village
open MatrixStudentization BlockSandwich BlockPaper
noncomputable section
universe u
local instance {d : ℕ} : Convexity.ConvexSpace ℝ (E d) := Convexity.ConvexSpace.ofModule

theorem regularScalar {d : ℕ} (hd : 0 < d) (a : E d) (ha : a ≠ 0) (c C : ℝ) (hc : 0 < c)
    (hC : 0 ≤ C) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∃ η > (0:ℝ), ∀ r : Row.{u} d c C, N ≤ r.g → r.driftSize < η →
      ∀ h : ℝ, |h| < η → ∀ z, |r.P.real {w | (inner ℝ a (Real.sqrt r.g • r.delta w)+h) /
        scale a (sandwich (r.samplePair w)) < z} - normalCDF z| ≤ e := by
  let p := e/8
  have hp : 0 < p := by unfold p; positivity
  let K := ballGaussianPerimeterConstant d
  let ρ := p/(|K|+1)
  have hr : 0 < ρ := div_pos hp (by positivity)
  have kr : K*ρ ≤ p := by
    have iden : ρ*(|K|+1) = p := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) hr.le]
  obtain ⟨L,_,tight⟩ := rootTight.{u} (d:=d) true hc hC p hp
  obtain ⟨n0,t0,ht0,h0⟩ := modulus tight
  obtain ⟨τ,hτ,sub⟩ := uniformScalarSubstitution a ha (1+8*C) c L hc ρ hr
  obtain ⟨n1,t1,ht1,h1⟩ := regularCovariance.{u} d c C hc hC false τ p hτ hp
  obtain ⟨n2,_,_,h2⟩ := regularGaussian.{u} d c C hd hc hC false p hp
  refine ⟨max (max n0 n1) n2,min (min t0 t1) τ,lt_min (lt_min ht0 ht1) hτ,?_⟩
  intro r hn hD h bh z
  obtain ⟨⟨hn0,hn1⟩,hn2⟩ := (and_congr_left fun _ => max_le_iff).mp (max_le_iff.mp hn)
  have d0 := (lt_min_iff.mp (lt_min_iff.mp hD).1).1
  have d1 := (lt_min_iff.mp (lt_min_iff.mp hD).1).2
  have co := rowConditioned r hC
  have base := scalarRowBound r a ha (1+8*C) L h hc co p ρ τ hr
    (h2 r hn2 (by simp)) (sub r.popPair co) (lt_min_iff.mp bh).2 hτ z
  apply base.trans
  change p + K*ρ + _ ≤ e
  dsimp only [p] at *
  linarith [h0 r hn0 (fun _ => d0),h1 r hn1 d1]

theorem regularVillage {d m : ℕ} (hd : 0 < d) (a : E d) (ha : a ≠ 0)
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∃ s > (0:ℝ), ∀ p : Panel.{u} d m B,
      GaussianOLSMoments.lowerForm p.Q c → GaussianOLSMoments.lowerForm (BlockScore.blockCov p.P p.S) c →
      N ≤ p.g → p.discrepancy a < s →
      ∀ z, |p.P.real {w | p.statistic a w < z} - normalCDF z| ≤ e := by
  obtain ⟨N,η,hη,stat⟩ := regularScalar.{u} hd a ha c (rowEnvelope m B) hc (rowEnvelope_nonneg m B) e he
  obtain ⟨L,hL,inv⟩ := GaussianOLS.populationOperatorBounds d (1+gramEnvelope m B^(3/2:ℝ)) c hc
  obtain ⟨k,hk,op⟩ := opSizeEntryBound d
  let T := k*(2+2*(gramEnvelope m B)^2*L^2)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨N,min η (min (1/(L^2+1)) (η/(T+1))),
    lt_min hη (lt_min (by positivity) (div_pos hη (by positivity))),?_⟩
  intro p qlo jlo hn small z
  have hinv := (inv (p.Q,p.Q) ⟨p.qClass qlo,p.qClass qlo⟩).1
  obtain ⟨eta,hsmall⟩ := lt_min_iff.mp small
  obtain ⟨s1,s2⟩ := lt_min_iff.mp hsmall
  have av := (le_max_left p.avgSq |p.bias a|).trans_lt s1
  have av' := (le_max_left p.avgSq |p.bias a|).trans_lt s2
  have nn : 0 ≤ p.avgSq := by unfold Panel.avgSq; positivity
  have ds : ‖p.shift‖ ≤ 1 := by
    have t := (lt_div_iff₀ (by positivity : 0 < L^2+1)).mp av
    nlinarith [p.shiftSq hinv, norm_nonneg p.shift, sq_nonneg (‖p.shift‖-1)]
  let r := p.toRow hc hB qlo jlo ds
  have dr : r.driftSize < η := by
    have b := p.driftBound hB hk.le op hinv
    have ee := (lt_div_iff₀ (by positivity : 0 < T+1)).mp av'
    change opSize (BlockScore.drift p.P p.U) < η
    change opSize (BlockScore.drift p.P p.U) ≤ T*p.avgSq at b
    nlinarith
  have b := stat r hn dr (p.bias a) ((le_max_right _ _).trans_lt eta) z
  have iden (w : p.Ω) : (inner ℝ a (Real.sqrt r.g • r.delta w)+p.bias a)/scale a (sandwich (r.samplePair w))
      = p.statistic a w := by
    change (inner ℝ a (Real.sqrt p.g • (p.estimate w-p.shift))+p.bias a) /
        scale a (sandwich (empGram p.K w, fittedMeat p.K p.U (fun t => p.estimate t-p.shift) w)) = _
    simp only [Panel.statistic,Panel.sampleV,p.gramEq, Panel.bias, real_inner_smul_right,inner_sub_right]
    ring
  simp only [iden] at b
  convert b using 4 <;> rfl

end
end GenericML.Village
