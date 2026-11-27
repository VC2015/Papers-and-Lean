import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Truncation for the standardized OLS influence vector. With a (2+η)-moment,
cutting each score at L=√n makes the probability of a change anywhere in the
row, the normalized centering shift, the covariance error and the scaled third
moment tend to zero. -/
open MeasureTheory Set Filter Finset
open scoped Topology
namespace GenericML.GaussianOLSTruncation
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def cutSet (X : Ω → E) (L : ℝ) : Set Ω := {w | L < ‖X w‖}
def clipped (X : Ω → E) (L : ℝ) : Ω → E := (cutSet X L)ᶜ.indicator X
def centered (X : Ω → E) (L : ℝ) (w : Ω) : E := clipped X L w - ∫ v,clipped X L v ∂μ

omit [NormedSpace ℝ E] in
private theorem cutSet_measurable {X : Ω → E} {L : ℝ} (hm : Measurable (fun w => ‖X w‖)) :
    MeasurableSet (cutSet X L) := measurableSet_lt measurable_const hm

omit [IsProbabilityMeasure μ] [NormedSpace ℝ E] in
/-- A single integral bounds all three discarded moments (d = 0,1,2). -/
theorem tailMoment {X : Ω → E} {p M L d : ℝ} (hL : 0 < L) (_hd : 0 ≤ d) (hdp : d ≤ p)
    (hm : Measurable (fun w => ‖X w‖)) (hi : Integrable (fun w => ‖X w‖^p) μ)
    (moment : (∫ w,‖X w‖^p ∂μ) ≤ M) :
    L^(p-d) * (∫ w in cutSet X L, ‖X w‖^d ∂μ) ≤ M := by
  rw [← integral_const_mul]
  have order : ∀ᵐ w ∂μ.restrict (cutSet X L), L^(p-d)*‖X w‖^d ≤ ‖X w‖^p := by
    filter_upwards [ae_restrict_mem (μ:=μ) (cutSet_measurable hm)] with w hw
    change L < ‖X w‖ at hw
    calc
      _ ≤ ‖X w‖^(p-d)*‖X w‖^d := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hL.le hw.le (sub_nonneg.mpr hdp)) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by rw [← Real.rpow_add (hL.trans hw),sub_add_cancel]
  exact ((integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg
    (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg (norm_nonneg _) _)) hi.integrableOn order).trans
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) hi)).trans moment

private theorem rpow2 (L η : ℝ) (hL : 0<L) : L^((2:ℝ)+η) = L^2 * L^η := by
  rw [Real.rpow_add hL,Real.rpow_two]

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
/-- The probability that a raw observation has been discarded. -/
theorem tailProbability {X : Ω → E} {η M L : ℝ} (hL : 0 < L) (hη : 0≤η)
    (hm : Measurable (fun w => ‖X w‖)) (hi : Integrable (fun w => ‖X w‖^((2:ℝ)+η)) μ)
    (moment : (∫ w,‖X w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    L^2 * L^η * μ.real (cutSet X L) ≤ M := by
  have b := tailMoment μ (p:=2+η) (d:=0) hL le_rfl (by linarith) hm hi moment
  simpa only [sub_zero, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one, rpow2 L η hL] using b

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
/-- The union bound allows arbitrary dependence of the clipping indicators. -/
theorem rowCutProbability {n : ℕ} (X : Fin n → Ω → E) {η M L : ℝ}
    (hn : (n:ℝ)=L^2) (hL : 0<L) (hη : 0≤η)
    (hm : ∀ i, Measurable (fun w => ‖X i w‖))
    (hi : ∀ i, Integrable (fun w => ‖X i w‖^((2:ℝ)+η)) μ)
    (moment : ∀ i, (∫ w,‖X i w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    μ.real (⋃ i, cutSet (X i) L) ≤ M/L^η := by
  have pos : 0 < L^2*L^η := by positivity
  have single (i : Fin n) : μ.real (cutSet (X i) L) ≤ M/(L^2*L^η) := by
    apply (le_div_iff₀ pos).2
    simpa only [mul_comm (μ.real _)] using tailProbability μ hL hη (hm i) (hi i) (moment i)
  have hav := (measureReal_iUnion_fintype_le (μ:=μ) (fun i => cutSet (X i) L)).trans
    (Finset.sum_le_sum (fun i _ => single i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hn] at hav
  have fac : L^2 * (M/(L^2*L^η)) = M/L^η := by
    field_simp [ne_of_gt hL,ne_of_gt (Real.rpow_pos_of_pos hL η)]
    ring
  rwa [fac] at hav

omit [IsProbabilityMeasure μ] in
theorem centeringShift {X : Ω → E} {η M L : ℝ} (hL : 0<L) (hη : 0≤η)
    (hm : Measurable (fun w => ‖X w‖)) (ix : Integrable X μ) (center : (∫ w,X w ∂μ) = 0)
    (hi : Integrable (fun w => ‖X w‖^((2:ℝ)+η)) μ)
    (moment : (∫ w,‖X w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    L*‖∫ w,clipped X L w ∂μ‖ ≤ M/L^η := by
  have ht := tailMoment μ (p:=2+η) (d:=1) hL (by norm_num) (by linarith) hm hi moment
  rw [show (2:ℝ)+η-1=1+η by ring,Real.rpow_add hL,Real.rpow_one] at ht
  simp only [Real.rpow_one] at ht
  have hs : MeasurableSet (cutSet X L) := cutSet_measurable hm
  have zm : (∫ w,clipped X L w ∂μ) = -(∫ w in cutSet X L,X w ∂μ) := by
    rw [clipped,integral_indicator hs.compl,setIntegral_compl hs ix,center,zero_sub]
  rw [zm,norm_neg]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2
  calc
    _ = (L*L^η)*‖∫ w in cutSet X L,X w ∂μ‖ := by ring
    _ ≤ (L*L^η)*(∫ w in cutSet X L,‖X w‖ ∂μ) := mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ _ := ht

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
theorem discardedSecondMoment {X : Ω → E} {η M L : ℝ} (hL : 0<L) (hη : 0≤η)
    (hm : Measurable (fun w => ‖X w‖)) (hi : Integrable (fun w => ‖X w‖^((2:ℝ)+η)) μ)
    (moment : (∫ w,‖X w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    (∫ w in cutSet X L, ‖X w‖^2 ∂μ) ≤ M/L^η := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).2
  rw [mul_comm]
  have ht := tailMoment μ (p:=2+η) (d:=2) hL (by norm_num) (by linarith) hm hi moment
  simpa only [show (2:ℝ)+η-2=η by ring,Real.rpow_two] using ht

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
theorem truncatedThirdMoment {X : Ω → E} {η M L : ℝ} (hL : 0<L) (hη : 0≤η) (small : η≤1)
    (hi : Integrable (fun w => ‖X w‖^((2:ℝ)+η)) μ)
    (moment : (∫ w,‖X w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    (∫ w,‖clipped X L w‖^3 ∂μ)/L ≤ M/L^η := by
  have each (w : Ω) : ‖clipped X L w‖^3 ≤ L^(1-η)*‖X w‖^((2:ℝ)+η) := by
    by_cases hx : w ∈ cutSet X L
    · simp only [clipped, indicator_of_not_mem (show w ∉ (cutSet X L)ᶜ from fun a => a hx),norm_zero,zero_pow (by decide: (3:ℕ) ≠ 0)]
      positivity
    · rw [clipped,indicator_of_mem (show w ∈ (cutSet X L)ᶜ from hx)]
      have lb : ‖X w‖ ≤ L := le_of_not_gt hx
      have powe := Real.rpow_le_rpow (norm_nonneg (X w)) lb (sub_nonneg.mpr small)
      calc
        _ = ‖X w‖^(1-η)*‖X w‖^((2:ℝ)+η) := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr small) (by linarith),
            show 1-η+(2+η)=(3:ℝ) by ring]
          exact (Real.rpow_natCast _ 3).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right powe (Real.rpow_nonneg (norm_nonneg _) _)
  have h := integral_mono_of_nonneg (ae_of_all μ (fun w => by positivity : ∀ w : Ω, 0 ≤ ‖clipped X L w‖^3))
    (hi.const_mul (L^(1-η))) (ae_of_all _ each)
  rw [integral_const_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left moment (Real.rpow_nonneg hL.le _))
  rw [Real.rpow_sub hL,Real.rpow_one] at h'
  apply (div_le_div_iff₀ hL (Real.rpow_pos_of_pos hL _)).2
  have a := mul_le_mul_of_nonneg_right h' (Real.rpow_pos_of_pos hL η).le
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hL η)] at a
  linarith


omit [NormedSpace ℝ E] [MeasurableSpace Ω] in
private theorem clipped_norm_le (X : Ω → E) (w : Ω) {L : ℝ} (hL : 0 ≤ L) :
    ‖clipped X L w‖ ≤ L := by
  by_cases h : w ∈ cutSet X L
  · rw [clipped, indicator_of_not_mem (show w ∉ (cutSet X L)ᶜ from fun p => p h), norm_zero]
    exact hL
  · rw [clipped, indicator_of_mem (show w ∈ (cutSet X L)ᶜ from h)]
    exact le_of_not_gt h

private theorem mean_norm_le (X : Ω → E) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ w,clipped X L w ∂μ‖ ≤ L := by
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono_of_nonneg (ae_of_all μ fun w => norm_nonneg (clipped X L w))
    (integrable_const L) (ae_of_all _ fun w => clipped_norm_le X w hL)
  simpa using h

/-- Recentring the truncated score costs only a fixed factor in its scaled
third moment. The argument also covers η=1 without a limiting argument. -/
theorem centeredThirdMoment {X : Ω → E} {η M L : ℝ} (hL : 0<L) (hη : 0≤η) (small : η≤1)
    (hm : Measurable (fun w => ‖X w‖)) (ix : Integrable X μ) (center : (∫ w,X w ∂μ) = 0)
    (hi : Integrable (fun w => ‖X w‖^((2:ℝ)+η)) μ)
    (moment : (∫ w,‖X w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    (∫ w,‖centered μ X L w‖^3 ∂μ)/L ≤ 8*(M/L^η) := by
  let W := clipped X L
  let m := ∫ w,W w ∂μ
  have iW : Integrable W μ := ix.indicator (cutSet_measurable hm).compl
  have iW3 : Integrable (fun w => ‖W w‖^3) μ := (integrable_const (L^3)).mono'
    (iW.aestronglyMeasurable.norm.pow 3) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (clipped_norm_le X w hL.le) 3)
  have mpos := norm_nonneg m
  have msmall : ‖m‖ ≤ L := mean_norm_le μ X hL.le
  have mshift : L*‖m‖ ≤ M/L^η := centeringShift μ hL hη hm ix center hi moment
  have mthird : ‖m‖^3 ≤ L*(M/L^η) := by
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mpos msmall 2) mpos
    nlinarith [mul_le_mul_of_nonneg_left mshift hL.le]
  have raw := (div_le_iff₀ hL).1 (truncatedThirdMoment μ hL hη small hi moment)
  have each (w : Ω) : ‖centered μ X L w‖^3 ≤ 4*(‖W w‖^3 + ‖m‖^3) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (W w) m) 3).trans
    nlinarith [mul_nonneg (sq_nonneg (‖W w‖-‖m‖)) (add_nonneg (norm_nonneg (W w)) mpos)]
  have iR : Integrable (fun w => ‖W w‖^3 + ‖m‖^3) μ := iW3.add (integrable_const _)
  have cmp := integral_mono_of_nonneg (ae_of_all μ (fun w => by positivity : ∀ w : Ω, 0 ≤ ‖centered μ X L w‖^3))
    (iR.const_mul 4) (ae_of_all _ each)
  rw [integral_const_mul,integral_add iW3 (integrable_const _)] at cmp
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at cmp
  change (∫ w,‖W w‖^3 ∂μ) ≤ M/L^η*L at raw
  apply (div_le_iff₀ hL).2
  linarith

/-- In each unit dual direction, clipping and recentring can only decrease
the score's second moment. The total decrease is at most twice the truncation rate. -/
theorem covarianceLoss [CompleteSpace E] (ℓ : E →L[ℝ] ℝ) (unit : ‖ℓ‖ ≤ 1)
    {X : Ω → E} {η M L : ℝ} (hL : 0<L) (hη : 0≤η)
    (hm : Measurable (fun w => ‖X w‖)) (ix : Integrable X μ) (center : (∫ w,X w ∂μ) = 0)
    (hi : Integrable (fun w => ‖X w‖^((2:ℝ)+η)) μ)
    (moment : (∫ w,‖X w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    let loss := (∫ w, (ℓ (X w))^2 ∂μ) - ∫ w, (ℓ (centered μ X L w))^2 ∂μ
    0 ≤ loss ∧ loss ≤ 2*(M/L^η) := by
  let T := cutSet X L
  let W := clipped X L
  let m := ∫ w,W w ∂μ
  let q := fun w => (ℓ (X w))^2
  let qW := fun w => (ℓ (W w))^2
  have hT : MeasurableSet T := cutSet_measurable hm
  have hℓ (v : E) : |ℓ v| ≤ ‖v‖ := (ℓ.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right unit (norm_nonneg v))
  have smallq (v : E) : (ℓ v)^2 ≤ ‖v‖^2 := sq_le_sq' (abs_le.1 (hℓ v)).1 (abs_le.1 (hℓ v)).2
  have qmajor (w : Ω) : q w ≤ 1+‖X w‖^((2:ℝ)+η) := by
    apply (smallq (X w)).trans
    by_cases hb : ‖X w‖ ≤ 1
    · have b := pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith [Real.rpow_nonneg (norm_nonneg (X w)) ((2:ℝ)+η)]
    · rw [← Real.rpow_two]
      linarith [Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hb)) (show (2:ℝ) ≤ 2+η by linarith)]
  have iq : Integrable q μ := ((integrable_const (1:ℝ)).add hi).mono'
    ((ℓ.integrable_comp ix).aestronglyMeasurable.pow 2) (ae_of_all _ fun w => by
      change |(ℓ (X w))^2| ≤ _
      rw [abs_of_nonneg (sq_nonneg _)]; exact qmajor w)
  have iW : Integrable W μ := ix.indicator hT.compl
  have ℓW := ℓ.integrable_comp iW
  have qWeq : qW = Tᶜ.indicator q := by
    funext w
    by_cases h : w ∈ Tᶜ <;> simp [qW,q,W,clipped,Set.indicator_apply,T] at h ⊢ <;> simp [h]
  have iqW : Integrable qW μ := qWeq ▸ iq.indicator hT.compl
  have first : (∫ w, q w ∂μ) - (∫ w,qW w ∂μ) = ∫ w in T,q w ∂μ := by
    rw [qWeq,integral_indicator hT.compl, setIntegral_compl hT iq]; ring
  have variation (w : Ω) : (ℓ (centered μ X L w))^2 =
      qW w-2*(ℓ m)*(ℓ (W w)) + (ℓ m)^2 := by simp [centered,W,m,qW,map_sub]; ring
  have second : (∫ w,(ℓ (centered μ X L w))^2 ∂μ) = (∫ w,qW w ∂μ)-(ℓ m)^2 := by
    simp_rw [variation]
    have ir : Integrable (fun w => qW w - 2*ℓ m * (ℓ (W w))) μ := iqW.sub (ℓW.const_mul _)
    rw [integral_add ir (integrable_const _),
      integral_sub iqW (ℓW.const_mul _), integral_const_mul]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
    rw [ℓ.integral_comp_comm iW]; ring
  have tail := discardedSecondMoment μ hL hη hm hi moment
  have htq : (∫ w in T,q w ∂μ) ≤ M/L^η := by
    have iq2 : Integrable (fun w => ‖X w‖^2) μ := ((integrable_const (1:ℝ)).add hi).mono'
      (ix.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        change ‖X w‖^2 ≤ 1+‖X w‖^((2:ℝ)+η)
        by_cases hb : ‖X w‖ ≤ 1
        · nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,Real.rpow_nonneg (norm_nonneg (X w)) ((2:ℝ)+η)]
        · rw [← Real.rpow_two]
          linarith [Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hb)) (show (2:ℝ)≤2+η by linarith)])
    exact (integral_mono iq.integrableOn iq2.integrableOn (fun w => smallq (X w))).trans tail
  have hmshift : L*‖m‖ ≤ M/L^η := centeringShift μ hL hη hm ix center hi moment
  have hsqm : (ℓ m)^2 ≤ M/L^η := by
    apply (smallq m).trans
    have h := mul_le_mul_of_nonneg_right (mean_norm_le μ X hL.le) (norm_nonneg m)
    change ‖m‖*‖m‖ ≤ L*‖m‖ at h
    simpa only [pow_two] using h.trans hmshift
  change 0 ≤ (∫ w,q w ∂μ)-_ ∧ (∫ w,q w ∂μ)-_ ≤ _
  rw [second]
  have hpos : 0 ≤ ∫ w in T,q w ∂μ := integral_nonneg fun w => sq_nonneg _
  constructor <;> linarith [sq_nonneg (ℓ m)]

/-- Coupling the original row and the row of centered truncations. Outside
the union of tail events, their normalized sums differ only by the explicitly
bounded sum of the centering shifts. -/
theorem sumCoupling {n : ℕ} (X : Fin n → Ω → E) {η M L : ℝ}
    (hn : (n:ℝ)=L^2) (hL : 0<L) (hη : 0≤η)
    (hm : ∀ i, Measurable (fun w => ‖X i w‖)) (ix : ∀ i, Integrable (X i) μ)
    (zero : ∀ i, (∫ w,X i w ∂μ) = 0)
    (hi : ∀ i, Integrable (fun w => ‖X i w‖^((2:ℝ)+η)) μ)
    (moment : ∀ i, (∫ w,‖X i w‖^((2:ℝ)+η) ∂μ) ≤ M) :
    μ.real {w | M/L^η < ‖L⁻¹ • (∑ i,X i w) -
      L⁻¹ • (∑ i,centered μ (X i) L w)‖} ≤ M/L^η := by
  apply (measureReal_mono (μ:=μ) (s₂ := ⋃ i, cutSet (X i) L) ?_).trans
    (rowCutProbability μ X hn hL hη hm hi moment)
  intro w bad
  by_contra none
  have keep (i : Fin n) : w ∈ (cutSet (X i) L)ᶜ :=
    fun h => none (mem_iUnion.mpr ⟨i,h⟩)
  let m := fun i => ∫ s,clipped (X i) L s ∂μ
  have split (i : Fin n) : X i w-centered μ (X i) L w = m i := by
    change X i w-((cutSet (X i) L)ᶜ.indicator (X i) w - m i) = m i
    rw [indicator_of_mem (keep i)]; abel
  have shift (i : Fin n) : ‖m i‖ ≤ (M/L^η)/L := by
    apply (le_div_iff₀ hL).2
    rw [mul_comm]
    exact centeringShift μ hL hη (hm i) (ix i) (zero i) (hi i) (moment i)
  have total := (norm_sum_le univ m).trans (sum_le_sum (fun i _ => shift i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hn] at total
  apply (not_lt_of_ge _ : ¬ (M/L^η < _)) bad
  rw [← smul_sub,←sum_sub_distrib]
  simp only [split,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
  calc
    _ ≤ L⁻¹ * (L^2*((M/L^η)/L)) := mul_le_mul_of_nonneg_left total (inv_nonneg.mpr hL.le)
    _ = M/L^η := by field_simp [hL.ne']; ring

/-- For the threshold √n the common truncation rate vanishes at every η>0. -/
theorem rateTendsToZero (M : ℝ) {η : ℝ} (hη : 0<η) :
    Tendsto (fun n : ℕ => M/(Real.sqrt n)^η) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : 0 < 1/(2:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa [div_eq_mul_inv] using (((tendsto_rpow_atTop hη).comp hs).inv_tendsto_atTop).const_mul M

end
end GenericML.GaussianOLSTruncation
