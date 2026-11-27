import GenericMLGaussian.BlockScoreDefinitions
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Uniform moment bounds for the centered block scores, measured under
one regular conditional law. -/
open MeasureTheory ProbabilityTheory Finset Set Matrix
namespace GenericML.BlockScore
open GaussianOLS MatrixStudentization
noncomputable section
variable {d g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem centeredThird (U : Fin g → Ω → E d) (h3 : ∀ i, MemLp (U i) 3 P) (i : Fin g) :
    (∫ w, ‖centered P U i w‖^3 ∂P) ≤ 8 * ∫ w, ‖U i w‖^3 ∂P := by
  have hi := (h3 i).integrable (by norm_num)
  have hc := centered_memLp P U h3
  have cube : Integrable (fun w => ‖U i w‖^3) P := (h3 i).integrable_norm_pow'
  have j := (convexOn_pow (𝕜 := ℝ) 3).map_integral_le
    (continuous_id.pow 3).continuousOn isClosed_Ici
    (.of_forall fun w => norm_nonneg (U i w)) hi.norm cube
  have hm : ‖meanScore P U i‖^3 ≤ ∫ w, ‖U i w‖^3 ∂P :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm (U i)) 3).trans j
  have bound (w) : ‖centered P U i w‖^3 ≤ 4*(‖U i w‖^3+‖meanScore P U i‖^3) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 3).trans
    have b := add_pow_le (norm_nonneg (U i w)) (norm_nonneg (meanScore P U i)) 3
    norm_num at b
    exact b
  have h := integral_mono ((hc i).integrable_norm_pow' (p:=3))
    ((cube.add (integrable_const _)).const_mul 4) bound
  simp only [Pi.add_apply,integral_const_mul,integral_add cube (integrable_const _),integral_const,
    probReal_univ,one_smul] at h
  linarith

theorem centeredThirdAverage (U : Fin g → Ω → E d) (h3 : ∀ i, MemLp (U i) 3 P) {C : ℝ}
    (hC : (∑ i, ∫ w, ‖U i w‖^3 ∂P)/(g:ℝ) ≤ C) :
    (∑ i, ∫ w, ‖centered P U i w‖^3 ∂P)/(g:ℝ) ≤ 8*C := by
  have h := sum_le_sum (s:=univ) (fun i _ => centeredThird P U h3 i)
  rw [← mul_sum] at h
  calc
    _ ≤ (8*(∑ i, ∫ w, ‖U i w‖^3 ∂P))/(g:ℝ) :=
      div_le_div_of_nonneg_right h (Nat.cast_nonneg g)
    _ = 8*((∑ i, ∫ w, ‖U i w‖^3 ∂P)/(g:ℝ)) := by ring
    _ ≤ _ := by linarith

theorem blockCov_entry (hg : 0<g) (U : Fin g → Ω → E d) (h3 : ∀ i, MemLp (U i) 3 P)
    {C : ℝ} (hC : (∑ i, ∫ w, ‖U i w‖^3 ∂P)/(g:ℝ) ≤ C) (j k : Fin d) :
    |blockCov P U j k| ≤ 1+8*C := by
  let Z := centered P U
  have cz := centered_memLp P U h3
  have one (i : Fin g) : |∫ w, Z i w j*Z i w k ∂P| ≤ 1+∫ w, ‖Z i w‖^3 ∂P := by
    have h2 : MemLp (Z i) 2 P := (cz i).mono_exponent (by norm_num)
    have i3 : Integrable (fun w => ‖Z i w‖^3) P := (cz i).integrable_norm_pow'
    have ip := (h2.eval_piLp j).integrable_mul (h2.eval_piLp k)
    have pt (w) : ‖Z i w j*Z i w k‖ ≤ 1+‖Z i w‖^3 := by
      rw [norm_mul]
      have b := mul_le_mul (PiLp.norm_apply_le (Z i w) j) (PiLp.norm_apply_le (Z i w) k)
        (norm_nonneg _) (norm_nonneg _)
      apply b.trans
      by_cases h : ‖Z i w‖ ≤ 1
      · nlinarith [mul_le_mul h h (norm_nonneg _) zero_le_one,pow_nonneg (norm_nonneg (Z i w)) 3]
      · nlinarith [mul_nonneg (sq_nonneg ‖Z i w‖) (sub_nonneg.mpr (le_of_not_ge h))]
    have h := integral_mono ip.norm ((integrable_const 1).add i3) pt
    simp only [Pi.add_apply,integral_add (integrable_const _) i3,integral_const,probReal_univ,one_smul] at h
    exact (norm_integral_le_integral_norm (fun w => Z i w j*Z i w k)).trans h
  have hp : (0:ℝ)<g := by exact_mod_cast hg
  unfold blockCov
  rw [abs_div,abs_of_pos hp]
  have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=univ) (fun i _ => one i))
  have hsum := div_le_div_of_nonneg_right h hp.le
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,add_div,
    div_self hp.ne'] at hsum
  exact hsum.trans (add_le_add_right (centeredThirdAverage P U h3 hC) 1)

theorem blockCov_conditioned (hg : 0<g) (U : Fin g → Ω → E d) (h3 : ∀ i, MemLp (U i) 3 P)
    {C c : ℝ} (hC : (∑ i, ∫ w, ‖U i w‖^3 ∂P)/(g:ℝ) ≤ C)
    (low : ∀ v : Fin d → ℝ, c*(∑ i,(v i)^2) ≤ dotProduct (star v) (blockCov P U *ᵥ v)) :
    blockCov P U ∈ conditioned d (1+8*C) c := by
  refine ⟨fun j _ k _ => abs_le.mp (blockCov_entry P hg U h3 hC j k),?_,low⟩
  ext j k
  simp [blockCov,Matrix.conjTranspose_apply,mul_comm]

end
end GenericML.BlockScore
