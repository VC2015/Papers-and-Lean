import ExtremalQR.ScoreCovarianceSum
import ExtremalQR.QuantileCalibration

/-! Cross-level covariance of the sums of the stationary intermediate
regression scores. The conditional law supplies the diagonal; the
rare-event and mixing estimates control all other pairs. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.PointProcess
open KernelScores Intermediate Inversion TailQuantiles Classification Curvature
noncomputable section

private theorem hit_bound {X : Type*} (b q : X → ℝ) (a B : ℝ) (hb : ∀ x, |b x| ≤ B) (z : X × ℝ) :
    |weightedHit b q a z| ≤ B*(1+|a|) := by
  rw [weightedHit,abs_mul]
  apply mul_le_mul (hb _) _ (abs_nonneg _) ((abs_nonneg _).trans (hb z.1))
  apply (abs_sub _ _).trans
  apply add_le_add_right
  by_cases h : z.2 < q z.1 <;> simp [eventHit,h]

private theorem one_pair {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b c q r : X → ℝ) (B l k p : ℝ) (hp : 0 < p)
    (mb : Measurable b) (mc : Measurable c) (mq : Measurable q) (mr : Measurable r)
    (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B)
    (cut : ∀ x, QuantileCut (fun y => (κ x).real (Iic y)) (l*p) (q x) ∧
                QuantileCut (fun y => (κ x).real (Iic y)) (k*p) (r x))
    (cal : ∀ x, (κ x).real (Iio (q x)) = l*p ∧ (κ x).real (Iio (r x)) = k*p) :
    (∫ z, weightedHit b q (l*p) z*weightedHit c r (k*p) z ∂(μ ⊗ₘ κ)) =
        (∫ x, b x*c x ∂μ)*(min l k*p-(l*p)*(k*p)) := by
  have ig : Integrable (fun z => weightedHit b q (l*p) z*weightedHit c r (k*p) z) (μ ⊗ₘ κ) := by
    apply (integrable_const ((B*(1+|l*p|))*(B*(1+|k*p|)))).mono'
      ((measurable_weightedHit mb mq _).mul (measurable_weightedHit mc mr _)).aestronglyMeasurable
    exact .of_forall fun z => by
      change |_*_| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hit_bound b q (l*p) B hb z) (hit_bound c r (k*p) B hc z) (abs_nonneg _)
        ((abs_nonneg _).trans (hit_bound b q (l*p) B hb z))
  rw [Measure.integral_compProd ig,← integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have eq (y : ℝ) : weightedHit b q (l*p) (x,y)*weightedHit c r (k*p) (x,y) =
      (b x*c x)*((eventHit (Iio (q x)) y-l*p)*(eventHit (Iio (r x)) y-k*p)) := by
    dsimp [weightedHit]; ring
  simp_rw [eq,integral_const_mul]
  congr 1
  rcases le_total l k with h | h
  · have ord := ordered_cuts (cut x).1 (cut x).2 (mul_le_mul_of_nonneg_right h hp.le)
    simpa only [(cal x).1,(cal x).2,min_eq_left h] using
      nested_score_covariance (κ x) measurableSet_Iio measurableSet_Iio (Iio_subset_Iio ord)
  · have ord := ordered_cuts (cut x).2 (cut x).1 (mul_le_mul_of_nonneg_right h hp.le)
    simpa only [(cal x).1,(cal x).2,min_eq_right h,mul_comm] using
      nested_score_covariance (κ x) measurableSet_Iio measurableSet_Iio (Iio_subset_Iio ord)

private theorem zero_mean {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b q : X → ℝ) (a B : ℝ)
    (mb : Measurable b) (mq : Measurable q) (hb : ∀ x, |b x| ≤ B) (cal : ∀ x, (κ x).real (Iio (q x)) = a) :
    (∫ z, weightedHit b q a z ∂(μ ⊗ₘ κ)) = 0 := by
  simpa [kernelProjectedScore] using kernelProjectedScore_mean (ι := Unit) μ κ (fun _ => b)
    (fun _ => q) (fun _ => a) (fun _ => B) (fun _ => mb) (fun _ => mq) (fun _ => hb)
    (fun _ => ae_of_all _ cal)

private theorem level_normalization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S T : ℕ → Ω → ℝ) (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < p n)
    (l k d : ℝ) (hl : 0 < l) (hk : 0 < k)
    (lim : Tendsto (fun n => (∫ w, S n w*T n w ∂P)/((n:ℝ)*p n)) atTop (𝓝 d)) :
    Tendsto (fun n => ∫ w, (S n w/Real.sqrt (l*((n:ℝ)*p n))) *
      (T n w/Real.sqrt (k*((n:ℝ)*p n))) ∂P) atTop (𝓝 (d/Real.sqrt (l*k))) := by
  apply (lim.div_const (Real.sqrt (l*k))).congr'
  filter_upwards [hp,eventually_gt_atTop (0:ℕ)] with n pn nn
  have h : 0 ≤ (n:ℝ)*p n := mul_nonneg (Nat.cast_nonneg n) pn.le
  simp_rw [div_mul_div_comm,integral_div]
  rw [Real.sqrt_mul hl.le,Real.sqrt_mul hk.le,Real.sqrt_mul hl.le,div_div]
  congr 1
  nlinarith only [Real.mul_self_sqrt h,
    congrArg (fun z : ℝ => Real.sqrt l*Real.sqrt k*z) (Real.mul_self_sqrt h)]

/-- Cross-level second moments of the stationary regression scores with
the paper's level-specific square-root normalizations. -/
theorem regression_score_covariance {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (Z : ℕ → Ω → X × ℝ)
    (marg : ∀ i, MeasurePreserving (Z i) P (μ ⊗ₘ κ))
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (ref : Reference e F)
    (Q : ℝ → ℝ) (cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v))
    (K : X → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (rangeK : ∀ x, K x ∈ Icc lo hi)
    (r1 : TendstoUniformly (fun z x => (κ x).real (Iic z)/F z) K e.filter)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (pair : ∀ᶠ u in e.filter, ∀ i s : ℕ, 0 < s →
       P.real ({w | (Z i w).2 ≤ u} ∩ {w | (Z (i+s) w).2 ≤ u}) ≤ C*((μ ⊗ₘ κ).real {z | z.2 ≤ u})^2)
    (q : X → ℝ → ℝ) {ξ : ℝ} (dens : QuantileDensities Q q K ξ)
    (qc : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun v => (κ x).real (Iic v)) u (q x u))
    (b c : X → ℝ) (mb : Measurable b) (mc : Measurable c) (B : ℝ) (bp : 0 < B)
    (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B)
    (l k : ℝ) (hl : 0 < l) (hk : 0 < k)
    (mq : ∀ n, Measurable (fun x => q x (l*τ n))) (mr : ∀ n, Measurable (fun x => q x (k*τ n))) :
    let S := fun (v : ℝ) (d : X → ℝ) (n : ℕ) (w : Ω) =>
      ∑ i ∈ Finset.range n, weightedHit d (fun x => q x (v*τ n)) (v*τ n) (Z i w)
    Tendsto (fun n => ∫ w, (S l b n w/Real.sqrt (l*((n:ℝ)*τ n)))*(S k c n w/Real.sqrt (k*((n:ℝ)*τ n))) ∂P)
      atTop (𝓝 (((∫ x, b x*c x ∂μ)*min l k)/Real.sqrt (l*k))) := by
  intro S
  apply level_normalization P _ _ τ (tendsto_nhdsWithin_iff.mp hτ).2 l k _ hl hk
  let G := fun x t => (κ x).real (Iic t)
  have mG (t : ℝ) : Measurable (fun x => G x t) := (κ.measurable_coe measurableSet_Iic).ennreal_toReal
  have conditional (t : ℝ) : (μ ⊗ₘ κ).real {z : X × ℝ | z.2 ≤ t} = ∫ x, G x t ∂μ := by
    let E := {z : X × ℝ | z.2 ≤ t}
    have mE : MeasurableSet E := measurableSet_le measurable_snd measurable_const
    have h := Measure.integral_compProd (μ := μ) (κ := κ) ((integrable_const (1:ℝ)).indicator mE)
    rw [integral_indicator_const _ mE] at h
    simp only [smul_eq_mul,mul_one] at h
    apply h.trans
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (∫ y, (Iic t).indicator (fun _ => (1:ℝ)) y ∂κ x) = _
      simp [G,integral_indicator_const _ measurableSet_Iic]
  obtain ⟨ts,pos⟩ := tendsto_nhdsWithin_iff.mp hτ
  have ltau (v : ℝ) (hv : 0 < v) : Tendsto (fun n => v*τ n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ts.const_mul v,pos.mono fun n h => mul_pos hv h⟩
  have quant := ((ltau l hl).eventually qc).and ((ltau k hk).eventually qc)
  have ac := dens.calibration (fun x => κ x) qc hlo rangeK
  have calibrated := ((ltau l hl).eventually ac).and ((ltau k hk).eventually ac)
  let f := fun n => weightedHit b (fun x => q x (l*τ n)) (l*τ n)
  let g := fun n => weightedHit c (fun x => q x (k*τ n)) (k*τ n)
  have mf n : Measurable (f n) := measurable_weightedHit mb (mq n) _
  have mg n : Measurable (g n) := measurable_weightedHit mc (mr n) _
  let a := fun n i j => (∫ w, f n (Z i w)*g n (Z j w) ∂P) -
    (∫ w, f n (Z i w) ∂P)*(∫ w, g n (Z j w) ∂P)
  let v := fun n => (∫ z, f n z*g n z ∂(μ ⊗ₘ κ))-(∫ z, f n z ∂(μ ⊗ₘ κ))*(∫ z, g n z ∂(μ ⊗ₘ κ))
  have push (i) (h : X × ℝ → ℝ) (mh : Measurable h) : (∫ w, h (Z i w) ∂P) = ∫ z, h z ∂(μ ⊗ₘ κ) := by
    rw [← (marg i).map_eq,integral_map (marg i).measurable.aemeasurable mh.aestronglyMeasurable]
  have diag n i : a n i i = v n := by
    dsimp only [a,v]
    rw [push i (fun z => f n z*g n z) ((mf n).mul (mg n)),push i _ (mf n),push i _ (mg n)]
  have means : ∀ᶠ n in atTop, (∫ z, f n z ∂(μ ⊗ₘ κ)) = 0 ∧ (∫ z, g n z ∂(μ ⊗ₘ κ)) = 0 :=
    calibrated.mono fun n h => ⟨zero_mean μ κ b _ _ B mb (mq n) hb (fun x => (h.1 x).1),
      zero_mean μ κ c _ _ B mc (mr n) hc (fun x => (h.2 x).1)⟩
  let m := ∫ x, b x*c x ∂μ
  have vd : Tendsto (fun n => v n/τ n) atTop (𝓝 (m*min l k)) := by
    have h : Tendsto (fun n => m*min l k-(m*l*k)*τ n) atTop (𝓝 (m*min l k)) := by
      simpa using (tendsto_const_nhds (x := m*min l k)).sub (ts.const_mul (m*l*k))
    apply h.congr'
    filter_upwards [means,quant,calibrated,pos] with n mn qu ca hp
    dsimp only [v]
    rw [mn.1,mn.2,zero_mul,sub_zero,one_pair μ κ b c _ _ B l k _ hp mb mc (mq n) (mr n) hb hc
      (fun x => ⟨qu.1 x,qu.2 x⟩) (fun x => ⟨(ca.1 x).1,(ca.2 x).1⟩)]
    change _ = m*_/τ n
    field_simp [ne_of_gt (show 0 < τ n from hp)]; ring
  have fw := regression_score_lag_covariances P _ Z marg μ G mG conditional A ref Q cuts K hlo rangeK r1 τ hτ C M φ hC hM rate mix pair b c mb mc B bp hb hc l k hl hk _ _ mq mr
    (quant.mono fun n h x => ⟨h.1 x,h.2 x⟩)
  have bw := regression_score_lag_covariances P _ Z marg μ G mG conditional A ref Q cuts K hlo rangeK r1 τ hτ C M φ hC hM rate mix pair c b mc mb B bp hc hb k l hk hl _ _ mr mq
    (quant.mono fun n h x => ⟨h.2 x,h.1 x⟩)
  apply (score_covariance_sum τ pos a v _ diag vd fw (fun i => by
    simpa only [a,f,g,mul_comm] using bw i)).congr'
  filter_upwards [means] with n mn
  congr 1
  have ai (i j) : a n i j = ∫ w, f n (Z i w)*g n (Z j w) ∂P := by
    simp only [a,push i _ (mf n),mn.1,zero_mul,sub_zero]
  have ip i j : Integrable (fun w => f n (Z i w)*g n (Z j w)) P := by
    apply (integrable_const ((B*(1+|l*τ n|))*(B*(1+|k*τ n|)))).mono'
      (((mf n).comp (marg i).measurable).mul ((mg n).comp (marg j).measurable)).aestronglyMeasurable
    exact .of_forall fun w => by
      change |_*_| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hit_bound b (fun x => q x (l*τ n)) (l*τ n) B hb (Z i w)) (hit_bound c (fun x => q x (k*τ n)) (k*τ n) B hc (Z j w)) (abs_nonneg _)
        (mul_nonneg bp.le (by positivity))
  simp only [S,Finset.sum_mul_sum,ai]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => ip i j)]
  exact Finset.sum_congr rfl fun i _ => (integral_finset_sum _ fun j _ => ip i j).symm
end
end ExtremalQR.PointProcess
