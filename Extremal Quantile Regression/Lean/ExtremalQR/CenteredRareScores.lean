import ExtremalQR.SignedMixingScores
import ExtremalQR.KernelScores

/-! Lag covariances for the centered, signed regression scores of (9.45).
The joint-hit hypothesis is imposed on one event dominating both quantile
hits, as in (9.67). It need not hold separately on design-weight cells. -/
open Set Filter MeasureTheory
open scoped Topology
namespace ExtremalQR.PointProcess
open ExtremalQR.Intermediate ExtremalQR.KernelScores
noncomputable section

private theorem short_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A D : Set Ω) (ma : MeasurableSet A) (md : MeasurableSet D) (p C B : ℝ)
    (hp : 0 ≤ p) (hB : 0 ≤ B) (pa : P.real A = p) (pd : P.real D = p)
    (jp : P.real (A ∩ D) ≤ C*p^2) (f g : Ω → ℝ)
    (bf : ∀ w, |f w| ≤ B*(eventHit A w+p)) (bg : ∀ w, |g w| ≤ B*(eventHit D w+p)) :
    |(∫ w, f w*g w ∂P)-(∫ w, f w ∂P)*(∫ w, g w ∂P)| ≤ B^2*(C+7)*p^2 := by
  have hi (S : Set Ω) (ms : MeasurableSet S) : Integrable (eventHit S) P := (integrable_const _).indicator ms
  have hm (S : Set Ω) (ms : MeasurableSet S) : (∫ w, eventHit S w ∂P) = P.real S := by
    simp [eventHit,integral_indicator_const _ ms]
  have mean (S : Set Ω) (ms : MeasurableSet S) (ps : P.real S = p) (v : Ω → ℝ)
      (hv : ∀ w, |v w| ≤ B*(eventHit S w+p)) : |∫ w, v w ∂P| ≤ B*(p+p) := by
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (((hi S ms).add (integrable_const p)).const_mul B)
      (.of_forall hv)).trans_eq
    rw [integral_const_mul]
    change B*(∫ w, eventHit S w+p ∂P) = _
    rw [integral_add (hi S ms) (integrable_const p),hm S ms,ps]
    simp
  let e := fun w => eventHit (A ∩ D) w+eventHit A w*p+eventHit D w*p+p^2
  have ie : Integrable e P := ((((hi _ (ma.inter md)).add ((hi A ma).mul_const p)).add
    ((hi D md).mul_const p)).add (integrable_const _))
  have iden w : B*(eventHit A w+p)*(B*(eventHit D w+p)) = B^2*e w := by
    by_cases a : w ∈ A <;> by_cases d : w ∈ D <;> simp [e,eventHit,a,d] <;> ring
  have hpos (S : Set Ω) w : 0 ≤ eventHit S w := by by_cases h : w ∈ S <;> simp [eventHit,h]
  have prod : |∫ w, f w*g w ∂P| ≤ B^2*(P.real (A ∩ D)+p*p+p*p+p^2) := by
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (ie.const_mul (B^2)) ?_).trans_eq
    · rw [integral_const_mul]
      congr 1
      dsimp only [e]
      rw [integral_add (f := fun w => eventHit (A ∩ D) w+eventHit A w*p+eventHit D w*p)
          (((hi _ (ma.inter md)).add ((hi A ma).mul_const p)).add ((hi D md).mul_const p)) (integrable_const (p^2)),
        integral_add (f := fun w => eventHit (A ∩ D) w+eventHit A w*p)
          ((hi _ (ma.inter md)).add ((hi A ma).mul_const p)) ((hi D md).mul_const p),
        integral_add (hi _ (ma.inter md)) ((hi A ma).mul_const p)]
      simp [integral_mul_const,hm,ma,md,pa,pd]
    · exact .of_forall fun w => by
        change |f w*g w| ≤ B^2*e w
        rw [abs_mul,← iden]
        exact mul_le_mul (bf w) (bg w) (abs_nonneg _) (mul_nonneg hB (add_nonneg (hpos A w) hp))
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have bm := mul_le_mul (mean A ma pa f bf) (mean D md pd g bg) (abs_nonneg _) (mul_nonneg hB (by positivity))
  nlinarith only [add_le_add prod bm, mul_le_mul_of_nonneg_left jp (sq_nonneg B)]

/-- For each pair of levels and bounded signed design weights, the absolute
lag covariance sum for the actual centered scores is little-o of the mass
of their common tail envelope. The starting index can vary with the row. -/
theorem weightedHit_lag_sum {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (X × ℝ)) (Z : ℕ → Ω → X × ℝ)
    (marg : ∀ i, MeasurePreserving (Z i) P ν) (D : ℕ → Set (X × ℝ)) (md : ∀ n, MeasurableSet (D n))
    (p : ℕ → ℝ) (mass : ∀ n, ν.real (D n) = p n) (small : Tendsto p atTop (𝓝 0))
    (pos : ∀ᶠ n in atTop, 0 < p n) (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V) - P.real U * P.real V| ≤ M*(s:ℝ)^(-φ))
    (joint : ∀ᶠ n in atTop, ∀ t s : ℕ, 0 < s →
      P.real ((Z t ⁻¹' D n) ∩ (Z (t+s) ⁻¹' D n)) ≤ C*(p n)^2)
    (b c : X → ℝ) (mb : Measurable b) (mc : Measurable c) (B : ℝ) (bp : 0 < B)
    (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B)
    (q r : ℕ → X → ℝ) (mq : ∀ n, Measurable (q n)) (mr : ∀ n, Measurable (r n))
    (a d : ℕ → ℝ) (levels : ∀ᶠ n in atTop, a n ∈ Icc 0 (p n) ∧ d n ∈ Icc 0 (p n))
    (cover : ∀ᶠ n in atTop, ∀ z : X × ℝ, z.2 < q n z.1 ∨ z.2 < r n z.1 → z ∈ D n)
    (start : ℕ → ℕ) :
    let f := fun n => weightedHit b (q n) (a n)
    let g := fun n => weightedHit c (r n) (d n)
    Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n,
       |(∫ w, f n (Z (start n) w)*g n (Z (start n+s) w) ∂P) -
        (∫ w, f n (Z (start n) w) ∂P)*(∫ w, g n (Z (start n+s) w) ∂P)|)/p n)
      atTop (𝓝 0) := by
  intro f g
  have prob n t : P.real (Z t ⁻¹' D n) = p n :=
    (congrArg ENNReal.toReal ((marg t).measure_preimage (md n).nullMeasurableSet)).trans (mass n)
  have envelope {wgt cut : X → ℝ} {v p : ℝ} {A : Set (X × ℝ)} (bw : ∀ x, |wgt x| ≤ B)
      (hv : v ∈ Icc 0 p) (inc : ∀ z : X × ℝ, z.2 < cut z.1 → z ∈ A) (z : X × ℝ) :
      |weightedHit wgt cut v z| ≤ B*(eventHit A z+p) := by
    rw [weightedHit,abs_mul]
    apply mul_le_mul (bw _) _ (abs_nonneg _) bp.le
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hv.1]
    apply add_le_add _ hv.2
    by_cases hit : z.2 < cut z.1
    · simp [eventHit,hit,inc z hit]
    · by_cases mem : z ∈ A <;> simp [eventHit,hit,mem]
  apply rare_lag_sum small pos _ (B^2*(C+7)) ((2*B)^2*M) φ (by positivity) (by positivity) rate
  · filter_upwards [joint,levels,cover,pos] with n jp lv cv hp
    intro s hs
    apply short_covariance P _ _ ((marg _).measurable (md n)) ((marg _).measurable (md n))
      (p n) C B hp.le bp.le (prob _ _) (prob _ _) (jp _ _ hs)
    · exact fun w => envelope hb lv.1 (fun z h => cv z (Or.inl h)) _
    · exact fun w => envelope hc lv.2 (fun z h => cv z (Or.inr h)) _
  · filter_upwards [levels,small.eventually_lt_const zero_lt_one] with n lv hp
    intro s hs
    have bd (wgt cut : X → ℝ) (bw : ∀ x, |wgt x| ≤ B) (v : ℝ) (hv : v ∈ Icc 0 (p n)) (z : X × ℝ) :
        |weightedHit wgt cut v z| ≤ B := by
      rw [weightedHit,abs_mul]
      apply (mul_le_mul (bw _) _ (abs_nonneg _) bp.le).trans_eq (mul_one _)
      by_cases hit : z.2 < cut z.1
      · simp [eventHit,hit,abs_le]; constructor <;> linarith [hv.1,hv.2]
      · simp [eventHit,hit,abs_of_nonneg hv.1,hv.2.trans hp.le]
    rw [mul_assoc]
    exact bounded_score_covariance P _ _ (marg _).measurable (marg _).measurable _ _
      (measurable_weightedHit mb (mq n) _) (measurable_weightedHit mc (mr n) _) B bp
      (bd b (q n) hb _ lv.1) (bd c (r n) hc _ lv.2) _
      (fun U mU V mV => mix _ _ hs _ (field_hit Z (I := Iic (start n)) (show start n ≤ start n from le_rfl) mU) _
        (field_hit Z (I := Ici (start n+s)) (show start n+s ≤ start n+s from le_rfl) mV))
end
end ExtremalQR.PointProcess
