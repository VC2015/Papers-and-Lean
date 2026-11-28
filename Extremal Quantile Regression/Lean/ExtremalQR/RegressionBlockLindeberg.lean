import ExtremalQR.RegressionScoreEnvelope
import ExtremalQR.ScoreBlockLindeberg
open Set Filter MeasureTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open KernelScores Intermediate Classification Inversion TailQuantiles
noncomputable section

/-- Lindeberg's truncated second moment for blocks of arbitrary finite signed
projections of the actual centered quantile scores. The pair condition is
required only for the residual threshold in (9.67). -/
theorem regression_block_lindeberg {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (X × ℝ)) (Z : ℕ → Ω → X × ℝ)
    (mZ : ∀ i, Measurable (Z i))
    (μ : Measure X) [IsProbabilityMeasure μ] (G : X → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t, ν.real {z : X × ℝ | z.2 ≤ t} = ∫ x, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (ref : Reference e F)
    (Q : ℝ → ℝ) (cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v))
    (K : X → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (rangeK : ∀ x, K x ∈ Icc lo hi)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ))) (count : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop atTop)
    (C : ℝ) (hC : 0 ≤ C)
    (pair : ∀ᶠ u in e.filter, ∀ i s : ℕ, 0 < s →
       P.real ({w | (Z i w).2 ≤ u} ∩ {w | (Z (i+s) w).2 ≤ u}) ≤ C*(ν.real {z | z.2 ≤ u})^2)
    {d : ℕ} (l : Fin d → ℝ) (L : ℝ) (hL : 0 < L) (hl : ∀ j, l j ∈ Ioc 0 L)
    (b : Fin d → X → ℝ) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ j x, |b j x| ≤ B)
    (q : ℕ → Fin d → X → ℝ) (qc : ∀ᶠ n in atTop, ∀ j x, QuantileCut (G x) (l j*τ n) (q n j x))
    (m start : ℕ → ℕ) (hm : ∀ᶠ n in atTop, 0 < m n) (length : Tendsto (fun n : ℕ => (m n:ℝ)^3/n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    let Y := fun n w => ∑ i ∈ Finset.range (m n),
      kernelProjectedScore b (q n) (fun j => l j*τ n) (Z (start n+i) w)
    Tendsto (fun n : ℕ => (∫ w, if ε*Real.sqrt (n*τ n) < |Y n w| then (Y n w)^2 else 0 ∂P)/((m n:ℝ)*τ n))
      atTop (𝓝 0) := by
  intro Y
  obtain ⟨t,H,te,env⟩ := common_score_threshold ν μ G mG conditional A ref Q cuts K hlo rangeK r1 τ hτ L hL
  obtain ⟨small,pos⟩ := tendsto_nhdsWithin_iff.mp hτ
  let S := fun n i => {w | (Z (start n+i) w).2 ≤ t n}
  let c := B*(1+L)
  let D := (d:ℝ)*c+1
  have cp : 0 ≤ c := mul_nonneg hB (by linarith)
  have dp : 0 < D := by dsimp [D]; positivity
  apply rare_block_lindeberg P τ (pos.and (small.eventually_le_const zero_lt_one)) count m hm length S
    (fun n i => measurableSet_le (measurable_snd.comp (mZ _)) measurable_const)
    (C*H^2) (by positivity) _ Y D dp _ ε he
  · filter_upwards [te.eventually pair,env,pos] with n jp en pn i _ j _ ne
    have order (u v : ℕ) (h : u < v) : P.real (S n u ∩ S n v) ≤ C*H^2*(τ n)^2 := by
      have gap : 0 < v-u := Nat.sub_pos_of_lt h
      have x := jp (start n+u) (v-u) gap
      rw [show start n+u+(v-u) = start n+v by omega] at x
      have mass := (sq_le_sq₀ measureReal_nonneg (measureReal_nonneg.trans en.2.1)).mpr en.2.1
      exact x.trans ((mul_le_mul_of_nonneg_left mass hC).trans_eq (by ring))
    rcases lt_or_gt_of_ne ne with h | h
    · exact order i j h
    · rw [inter_comm]; exact order j i h
  · filter_upwards [env,pos,qc] with n en pn qu w
    change 0 < τ n at pn
    let I := fun i => eventHit (S n i) w
    have ip i : 0 ≤ I i := by by_cases h : w ∈ S n i <;> simp [I,eventHit,h]
    have score i j : |weightedHit (b j) (q n j) (l j*τ n) (Z (start n+i) w)| ≤ c*(I i+τ n) := by
      let z := Z (start n+i) w
      have hit : |eventHit (Iio (q n j z.1)) z.2| ≤ I i := by
        by_cases h : z.2 < q n j z.1
        · have mem : w ∈ S n i := h.le.trans (en.2.2 z.1 _ _ (mul_le_mul_of_nonneg_right (hl j).2 pn.le) (qu j z.1))
          simp [I,eventHit,h,mem]
        · simpa [eventHit,h] using ip i
      rw [weightedHit,abs_mul]
      apply (mul_le_mul (bound j _) (abs_sub _ _) (abs_nonneg _) hB).trans
      rw [abs_of_pos (mul_pos (hl j).1 pn)]
      dsimp only [c]; rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      nlinarith only [hit,mul_le_mul_of_nonneg_right (hl j).2 pn.le,mul_nonneg hL.le (ip i),pn]
    have projected i : |kernelProjectedScore b (q n) (fun j => l j*τ n) (Z (start n+i) w)| ≤ D*(I i+τ n) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum fun j _ => score i j).trans
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,D]
      nlinarith only [ip i,pn]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum fun i _ => projected i).trans_eq
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    simp [I,eventHit,Set.indicator,Finset.sum_boole]
end
end ExtremalQR.PointProcess
