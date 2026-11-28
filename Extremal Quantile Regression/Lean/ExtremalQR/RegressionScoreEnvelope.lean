import ExtremalQR.CenteredRareScores
import ExtremalQR.TailQuantiles

/-! One residual threshold suffices for all intermediate levels up to Lτ.
R1 and inversion at the reference quantile give both its covering property
and a marginal mass of order τ. This permits direct use of (9.67). -/
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
open TailQuantiles Classification Inversion
noncomputable section

theorem common_score_threshold {X : Type*} [MeasurableSpace X] (ν : Measure (X × ℝ))
    (μ : Measure X) [IsProbabilityMeasure μ] (G : X → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t, ν.real {z : X × ℝ | z.2 ≤ t} = ∫ x, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (ref : Reference e F)
    (Q : ℝ → ℝ) (cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v))
    (K : X → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (rangeK : ∀ x, K x ∈ Icc lo hi)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ))) (L : ℝ) (hL : 0 < L) :
    ∃ (t : ℕ → ℝ) (H : ℝ), Tendsto t atTop e.filter ∧
      ∀ᶠ n in atTop, L*τ n ≤ ν.real {z : X × ℝ | z.2 ≤ t n} ∧
        ν.real {z : X × ℝ | z.2 ≤ t n} ≤ H*τ n ∧
        ∀ x v y, v ≤ L*τ n → QuantileCut (G x) v y → y ≤ t n := by
  let d := 4*(L+1)/lo
  have hd : 0 < d := by dsimp [d]; positivity
  let t := fun n => Q (d*τ n)
  have vlim : Tendsto (fun n => d*τ n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hτ).1.const_mul d,
      (tendsto_nhdsWithin_iff.mp hτ).2.mono (fun n hn => mul_pos hd hn)⟩
  have cq := vlim.eventually cuts
  have endpoint : Tendsto t atTop e.filter := quantileToEndpoint ref vlim cq
  have level : Tendsto (fun n => F (t n)/(d*τ n)) atTop (𝓝 1) := (A.atQuantile ref vlim cq).level
  refine ⟨t,(|hi|+lo)*2*d,endpoint,?_⟩
  filter_upwards [endpoint.eventually (Metric.tendstoUniformly_iff.mp r1 (lo/2) (half_pos hlo)),
    level.eventually_const_lt (show (1/2:ℝ)<1 by norm_num),level.eventually_lt_const (show (1:ℝ)<2 by norm_num),
    (tendsto_nhdsWithin_iff.mp hτ).2] with n close lower upper hp
  change 0 < τ n at hp
  have vp := mul_pos hd hp
  have fl := (lt_div_iff₀ vp).mp lower
  have fu := (div_lt_iff₀ vp).mp upper
  have fp : 0 < F (t n) := lt_trans (by positivity) fl
  have cancel : lo*d = 4*(L+1) := by dsimp [d]; field_simp
  have bounds (x) : L*τ n < G x (t n) ∧ G x (t n) ≤ (|hi|+lo)*2*d*τ n := by
    have err := close x
    simp only [Real.dist_eq,abs_lt] at err
    have gl : lo/2 < G x (t n)/F (t n) := by linarith [(rangeK x).1]
    have gu : G x (t n)/F (t n) ≤ |hi|+lo := by linarith [(rangeK x).2,le_abs_self hi]
    constructor
    · have h := mul_lt_mul_of_pos_left fl (half_pos hlo)
      nlinarith only [(lt_div_iff₀ fp).mp gl,h,congrArg (fun z : ℝ => z*τ n) cancel,hp]
    · have up := mul_le_mul_of_nonneg_left fu.le (add_nonneg (abs_nonneg hi) hlo.le)
      linarith only [(div_le_iff₀ fp).mp gu,up]
  have gi : Integrable (fun x => G x (t n)) μ :=
    (integrable_const ((|hi|+lo)*2*d*τ n)).mono' (mG _).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg ((mul_pos hL hp).le.trans (bounds x).1.le)]; exact (bounds x).2)
  rw [conditional]
  refine ⟨?_,?_,?_⟩
  · simpa using integral_mono (μ := μ) (integrable_const (L*τ n)) gi (fun x => (bounds x).1.le)
  · simpa using integral_mono (μ := μ) gi (integrable_const ((|hi|+lo)*2*d*τ n)) (fun x => (bounds x).2)
  · intro x v y hv cut
    exact le_of_not_gt (fun h => ((not_le_of_gt (bounds x).1) ((cut.below _ h).trans hv)))
/-- The absolute lag covariances of two centered regression-score coordinates
are o(τ) directly from R1, the two conditional quantile cuts, polynomial
mixing and (9.67) for residual thresholds near their lower endpoint. -/
theorem regression_score_lag_covariances {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (X × ℝ)) (Z : ℕ → Ω → X × ℝ)
    (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure X) [IsProbabilityMeasure μ] (G : X → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t, ν.real {z : X × ℝ | z.2 ≤ t} = ∫ x, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (ref : Reference e F)
    (Q : ℝ → ℝ) (cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v))
    (K : X → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (rangeK : ∀ x, K x ∈ Icc lo hi)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (pair : ∀ᶠ u in e.filter, ∀ i s : ℕ, 0 < s →
       P.real ({w | (Z i w).2 ≤ u} ∩ {w | (Z (i+s) w).2 ≤ u}) ≤ C*(ν.real {z | z.2 ≤ u})^2)
    (b c : X → ℝ) (mb : Measurable b) (mc : Measurable c) (B : ℝ) (bp : 0 < B)
    (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B)
    (l k : ℝ) (hl : 0 < l) (hk : 0 < k) (q r : ℕ → X → ℝ)
    (mq : ∀ n, Measurable (q n)) (mr : ∀ n, Measurable (r n))
    (quant : ∀ᶠ n in atTop, ∀ x, QuantileCut (G x) (l*τ n) (q n x) ∧ QuantileCut (G x) (k*τ n) (r n x))
    (start : ℕ → ℕ) :
    let f := fun n => KernelScores.weightedHit b (q n) (l*τ n)
    let g := fun n => KernelScores.weightedHit c (r n) (k*τ n)
    Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n,
       |(∫ w, f n (Z (start n) w)*g n (Z (start n+s) w) ∂P) -
        (∫ w, f n (Z (start n) w) ∂P)*(∫ w, g n (Z (start n+s) w) ∂P)|)/τ n)
      atTop (𝓝 0) := by
  intro f g
  let L := max l k
  have hL := hl.trans_le (le_max_left l k)
  obtain ⟨t,H,te,env⟩ := common_score_threshold ν μ G mG conditional A ref Q cuts K hlo rangeK r1 τ hτ L hL
  let D := fun n => {z : X × ℝ | z.2 ≤ t n}
  let p := fun n => ν.real (D n)
  have md (n) : MeasurableSet (D n) := measurableSet_le measurable_snd measurable_const
  obtain ⟨small,positive⟩ := tendsto_nhdsWithin_iff.mp hτ
  have ps : Tendsto p atTop (𝓝 0) := squeeze_zero' (.of_forall fun n => measureReal_nonneg)
    (env.mono fun _ h => h.2.1) (by simpa using small.const_mul H)
  have pp : ∀ᶠ n in atTop, 0 < p n := (env.and positive).mono fun n h => (mul_pos hL h.2).trans_le h.1.1
  have upper (n) (h : 0 < τ n) : l*τ n ≤ L*τ n ∧ k*τ n ≤ L*τ n :=
    ⟨mul_le_mul_of_nonneg_right (le_max_left _ _) h.le,mul_le_mul_of_nonneg_right (le_max_right _ _) h.le⟩
  have est := weightedHit_lag_sum P ν Z marg D md p (fun _ => rfl) ps pp C M φ hC hM rate mix
    (te.eventually pair) b c mb mc B bp hb hc q r mq mr (fun n => l*τ n) (fun n => k*τ n)
    ((env.and positive).mono fun n h => ⟨⟨(mul_pos hl h.2).le,(upper n h.2).1.trans h.1.1⟩,
      ⟨(mul_pos hk h.2).le,(upper n h.2).2.trans h.1.1⟩⟩)
    (by
      filter_upwards [env,quant,positive] with n en qu hp z hit
      rcases hit with h | h
      · exact h.le.trans (en.2.2 z.1 _ _ (upper _ hp).1 (qu _).1)
      · exact h.le.trans (en.2.2 z.1 _ _ (upper _ hp).2 (qu _).2)) start
  let S := fun n => ∑ s ∈ Finset.Ico 1 n,
    |(∫ w, f n (Z (start n) w)*g n (Z (start n+s) w) ∂P) -
        (∫ w, f n (Z (start n) w) ∂P)*(∫ w, g n (Z (start n+s) w) ∂P)|
  change Tendsto (fun n => S n/p n) atTop (𝓝 0) at est
  have nn n : 0 ≤ S n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply squeeze_zero' (positive.mono fun n hn => div_nonneg (nn n) hn.le) _
    (show Tendsto (fun n => S n/p n*H) atTop (𝓝 0) by simpa using est.mul_const H)
  filter_upwards [env,positive,pp] with n hn ht hp
  apply (div_le_iff₀ ht).mpr
  calc
    S n = S n/p n * p n := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ S n/p n * (H*τ n) := mul_le_mul_of_nonneg_left hn.2.1 (div_nonneg (nn n) hp.le)
    _ = _ := (mul_assoc _ _ _).symm
end
end ExtremalQR.PointProcess
