import Mathlib

/-! The proof of Lemma 9.7 needs finitely many favorable marks in each design
region. Independence gives infinitely many visits to every region with
positive probability. A finite selection of such visits already bounds
every sublevel set of the limiting criterion. -/

namespace ExtremalQR.Tightness

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

/-- Independent marks with common positive mass on each of a countable
family of regions visit each region infinitely often, simultaneously.
The paper uses this with finitely many PJ regions. -/
theorem ae_region_visits {Ω D I : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [Countable I] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → D) (R : I → Set D) (hm : ∀ n, Measurable (X n))
    (hR : ∀ j, MeasurableSet (R j)) (hind : iIndepFun X μ)
    (p : I → ℝ≥0∞) (hp : ∀ j, p j ≠ 0)
    (hmass : ∀ j n, μ (X n ⁻¹' R j) = p j) :
    ∀ᵐ ω ∂μ, ∀ j, Set.Infinite {n | X n ω ∈ R j} := by
  apply ae_all_iff.mpr
  intro j
  let s : ℕ → Set Ω := fun n => X n ⁻¹' R j
  have hm' : ∀ n, MeasurableSet (s n) := fun n => hm n (hR j)
  have hi : iIndepSet s μ := (iIndepSet_iff_meas_biInter hm').mpr fun S =>
    hind.measure_inter_preimage_eq_mul S (sets := fun _ => R j) (fun _ _ => hR j)
  have hinf : ∑' n, μ (s n) = ∞ := by
    simp only [s, hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (hp j)
  have hv : limsup s atTop ∈ ae μ := (mem_ae_iff_prob_eq_one
    (MeasurableSet.measurableSet_limsup hm')).mpr (measure_limsup_eq_one hm' hi hinf)
  filter_upwards [hv] with ω hω
  exact Nat.frequently_atTop_iff_infinite.mp (mem_limsup_iff_frequently_mem.mp hω)

/-- A finite partial sum of the uncentered Poisson criterion (4.12). -/
def partialCriterion {E : Type*} (m : E → ℝ) (x : ℕ → E → ℝ) (J : ℕ → ℝ)
    (k : ℝ) (s : Finset ℕ) (z : E) : ℝ :=
  -k * m z + ∑ i ∈ s, max (x i z - J i) 0

/-- Positive hinges allow the complete criterion to be defined by its
supremum over finite sets. In particular it may be infinite on the
type-2 boundary. -/
def criterion {E : Type*} (m : E → ℝ) (x : ℕ → E → ℝ) (J : ℕ → ℝ)
    (k : ℝ) (z : E) : EReal :=
  ⨆ s : Finset ℕ, (partialCriterion m x J k s z : EReal)

/-- For a unit intercept direction `e`, having PJ on the nonnegative
half-space also controls vectors whose first coordinate is slightly
negative. This proves the geometric step preceding (9.78). -/
theorem pj_extend {E I A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : E →ₗ[ℝ] ℝ) (e : E) (he : ‖e‖ = 1) (hme : m e = 1)
    (X : A → E →ₗ[ℝ] ℝ) (R : I → Set A)
    (hx : ∀ x, X x e = 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hPJ : ∀ z, 0 ≤ m z → ∃ j, ∀ a ∈ R j, δ * ‖z‖ ≤ X a z) :
    ∃ ε > 0, ∀ z, -ε * ‖z‖ ≤ m z →
      ∃ j, ∀ a ∈ R j, (δ/2) * ‖z‖ ≤ X a z := by
  let ε := δ / (2 * (1+δ))
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hcoef : ε * (1+δ) = δ/2 := by
    dsimp [ε]
    field_simp
    ring
  refine ⟨ε, hε, ?_⟩
  intro z hz
  by_cases hpos : 0 ≤ m z
  · obtain ⟨j, hj⟩ := hPJ z hpos
    exact ⟨j, fun a ha => (by nlinarith [hj a ha, norm_nonneg z])⟩
  let w := z - (m z) • e
  have hw : m w = 0 := by simp [w, hme]
  obtain ⟨j, hj⟩ := hPJ w hw.ge
  have hnorm : ‖z‖ ≤ ‖w‖ - m z := by
    calc ‖z‖ = ‖w + m z • e‖ := by simp [w]
         _ ≤ ‖w‖ + ‖m z • e‖ := norm_add_le _ _
         _ = _ := by simp [norm_smul, he, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hpos), sub_eq_add_neg]
  refine ⟨j, ?_⟩
  intro a ha
  have heval : X a w = X a z - m z := by simp [w, hx]
  have hbound := hj a ha
  rw [heval] at hbound
  have hc := congrArg (· * ‖z‖) hcoef
  have hweighted := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+δ by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hnorm hδ.le]

/-- On any path that visits every PJ region infinitely often, each
finite sublevel set of (4.12) is bounded. The `δ` and `ε` hypotheses
are the uniform directional margin supplied by `pj_extend`. -/
theorem sublevels_bounded {E I : Type*} [SeminormedAddCommGroup E] [Fintype I]
    (m : E → ℝ) (x : ℕ → E → ℝ) (J : ℕ → ℝ) (R : I → Set ℕ)
    (hR : ∀ j, (R j).Infinite)
    (k δ ε : ℝ) (hk : 0 < k) (hδ : 0 < δ) (hε : 0 < ε)
    (hm : ∀ z, m z ≤ ‖z‖)
    (hPJ : ∀ z, -ε * ‖z‖ ≤ m z → ∃ j, ∀ i ∈ R j, δ * ‖z‖ ≤ x i z)
    (K : ℝ) : ∃ B : ℝ, ∀ z, criterion m x J k z ≤ K → ‖z‖ ≤ B := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt (k/δ)
  have hgap : 0 < (L : ℝ)*δ - k := sub_pos.mpr ((div_lt_iff₀ hδ).mp hL)
  choose S hS hn using fun j => (hR j).exists_subset_card_eq L
  let C := ∑ j, ∑ i ∈ S j, |J i|
  refine ⟨max (K/(k*ε)) ((K+C)/((L : ℝ)*δ-k)), ?_⟩
  intro z hz
  have hpart (s : Finset ℕ) : partialCriterion m x J k s z ≤ K :=
    EReal.coe_le_coe_iff.mp ((le_iSup (fun s => (partialCriterion m x J k s z : EReal)) s).trans hz)
  by_cases hmz : -ε*‖z‖ ≤ m z
  · obtain ⟨j, hj⟩ := hPJ z hmz
    have hs : (L : ℝ)* (δ*‖z‖) - (∑ i ∈ S j, |J i|) ≤
        ∑ i ∈ S j, max (x i z - J i) 0 := by
      have hsum := Finset.sum_le_sum (s := S j)
        (f := fun i => δ*‖z‖ - |J i|)
        (g := fun i => max (x i z-J i) 0) (fun i hi =>
          (sub_le_sub (hj i (hS j hi)) (le_abs_self _)).trans (le_max_left _ _))
      simpa [Finset.sum_sub_distrib, hn] using hsum
    have hC : ∑ i ∈ S j, |J i| ≤ C :=
      Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun i _ => abs_nonneg (J i)))
        (Finset.mem_univ j)
    have hfit := hpart (S j)
    unfold partialCriterion at hfit
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hgap).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hm z) hk.le]
  · have hfit := hpart ∅
    simp [partialCriterion] at hfit
    apply le_trans _ (le_max_left _ _)
    apply (le_div_iff₀ (mul_pos hk hε)).mpr
    nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge hmz) hk]

/-- Closed sublevels and one compact nonempty sublevel give a global
minimum. Intersect the anchor sublevel with each competitor's sublevel.
These closed sets are nested by their criterion values. -/
theorem minimum_of_compact_sublevel {E V : Type*} [TopologicalSpace E] [LinearOrder V]
    (Q : E → V) (c : E) (hc : IsCompact {z | Q z ≤ Q c})
    (hclosed : ∀ y, IsClosed {z | Q z ≤ Q y}) : ∃ a, ∀ y, Q a ≤ Q y := by
  classical
  letI : Nonempty E := ⟨c⟩
  let A (y : E) := {z | Q z ≤ Q c} ∩ {z | Q z ≤ Q y}
  have hdir : Directed (· ⊇ ·) A := by
    intro y z
    rcases le_total (Q y) (Q z) with h | h
    · exact ⟨y, fun _ hv => hv, fun _ hv => ⟨hv.1, hv.2.trans h⟩⟩
    · exact ⟨z, fun _ hv => ⟨hv.1, hv.2.trans h⟩, fun _ hv => hv⟩
  have hne (y : E) : (A y).Nonempty := by
    rcases le_total (Q y) (Q c) with h | h
    · exact ⟨y, h, le_rfl⟩
    · exact ⟨c, le_rfl, h⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hdir hne (fun y => hc.inter_right (hclosed y)) (fun y => (hclosed c).inter (hclosed y))
  exact ⟨a, fun y => (Set.mem_iInter.mp ha y).2⟩

/-- The finite sums are continuous in the coefficient. Their supremum
therefore has closed sublevel sets, including sublevels at the boundary
of the effective domain. -/
theorem closed_sublevel {E : Type*} [TopologicalSpace E]
    (m : E → ℝ) (x : ℕ → E → ℝ) (J : ℕ → ℝ) (k : ℝ)
    (hm : Continuous m) (hx : ∀ n, Continuous (x n)) (v : EReal) :
    IsClosed {z | criterion m x J k z ≤ v} := by
  have heq : {z | criterion m x J k z ≤ v} =
      ⋂ s : Finset ℕ, {z | (partialCriterion m x J k s z : EReal) ≤ v} := by
    ext z
    simp [criterion]
  rw [heq]
  apply isClosed_iInter
  intro s
  apply isClosed_le _ continuous_const
  apply continuous_coe_real_ereal.comp
  unfold partialCriterion
  fun_prop

/-- Past the last point below the fitted anchor, every new hinge at that
anchor vanishes. This supplies a finite criterion value in (9.74). -/
theorem finite_anchor {E : Type*}
    (m : E → ℝ) (x : ℕ → E → ℝ) (J : ℕ → ℝ) (k : ℝ) (c : E)
    (h : ∀ᶠ n in atTop, x n c ≤ J n) :
    ∃ K : ℝ, criterion m x J k c ≤ K := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨partialCriterion m x J k (Finset.range N) c, iSup_le fun s => EReal.coe_le_coe_iff.mpr ?_⟩
  unfold partialCriterion
  apply add_le_add_left
  have hu : (∑ i ∈ s, max (x i c - J i) 0) ≤
      ∑ i ∈ s ∪ Finset.range N, max (x i c - J i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => le_max_right _ _)
  refine hu.trans (le_of_eq ?_)
  symm
  apply Finset.sum_subset Finset.subset_union_right
  intro i _ hi
  have hi' : N ≤ i := by simpa using hi
  exact max_eq_right (sub_nonpos.mpr (hN i hi'))

/-- A real-valued optimum is attained on `S`, and one finite ball
contains all minimizers. -/
def finiteMinimizers {E : Type*} [Norm E] (S : Set E) (Q : E → EReal) : Prop :=
  (∃ a ∈ S, ⊥ < Q a ∧ Q a < ⊤ ∧ ∀ z ∈ S, Q a ≤ Q z) ∧
  (∃ B : ℝ, ∀ a ∈ S, (∀ z ∈ S, Q a ≤ Q z) → ‖a‖ ≤ B)

/-- Almost surely the Poisson regression criterion attains a finite
minimum and its full minimizer set is bounded. The one arrival
hypothesis says that only finitely many normalized points lie below the
intercept anchor `-1`. The following lemmas derive it for (4.6). -/
theorem ae_finite_minimizers
    {Ω D I E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → D) (R : I → Set D) (hmX : ∀ n, Measurable (X n))
    (hR : ∀ j, MeasurableSet (R j)) (hind : iIndepFun X μ)
    (p : I → ℝ≥0∞) (hp : ∀ j, p j ≠ 0) (hmass : ∀ j n, μ (X n ⁻¹' R j) = p j)
    (m : E →L[ℝ] ℝ) (e : E) (he : ‖e‖ = 1) (hme : m e = 1) (hm : ∀ z, m z ≤ ‖z‖)
    (eval : D → E →L[ℝ] ℝ) (hx : ∀ d, eval d e = 1)
    (δ k : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (hPJ : ∀ z, 0 ≤ m z → ∃ j, ∀ d ∈ R j, δ * ‖z‖ ≤ eval d z)
    (S : Set E) (hS : IsClosed S) (hcS : -e ∈ S)
    (J : ℕ → Ω → ℝ) (hJ : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, -1 ≤ J n ω) :
    ∀ᵐ ω ∂μ, finiteMinimizers S (criterion m (fun i => eval (X i ω)) (fun i => J i ω) k) := by
  obtain ⟨ε, hε, hPJ'⟩ := pj_extend m.toLinearMap e he hme
    (fun d => (eval d).toLinearMap) R hx δ hδ hPJ
  filter_upwards [ae_region_visits X R hmX hR hind p hp hmass, hJ] with ω hw hω
  let x : ℕ → E → ℝ := fun i => eval (X i ω)
  let Q := criterion m x (fun i => J i ω) k
  have hc : ∀ᶠ n in atTop, x n (-e) ≤ J n ω := by
    filter_upwards [hω] with n hn
    simpa [x, hx] using hn
  obtain ⟨K, hK⟩ := finite_anchor m x (fun i => J i ω) k (-e) hc
  obtain ⟨B, hB⟩ := sublevels_bounded m x (fun i => J i ω) (fun j => {i | X i ω ∈ R j})
    hw k (δ/2) ε hk (half_pos hδ) hε hm (fun z hz => by
      obtain ⟨j,hj⟩ := hPJ' z hz
      exact ⟨j, fun i hi => hj (X i ω) hi⟩) K
  have hclosed (z : E) : IsClosed {y | Q y ≤ Q z} :=
    closed_sublevel _ _ _ _ m.continuous (fun i => (eval (X i ω)).continuous) _
  have hcompact : IsCompact {y | Q y ≤ Q (-e)} :=
    (isCompact_closedBall (0 : E) B).of_isClosed_subset (hclosed _) (fun y hy => by
      simpa [Metric.mem_closedBall] using hB y (hy.trans hK))
  let c : S := ⟨-e, hcS⟩
  obtain ⟨a, ha⟩ := minimum_of_compact_sublevel (fun y : S => Q y) c
    (hS.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hcompact)
    (fun y => (hclosed y).preimage continuous_subtype_val)
  have hbot : (⊥ : EReal) < Q a :=
    (EReal.bot_lt_coe (partialCriterion m x (fun i => J i ω) k ∅ a)).trans_le
      (le_iSup (fun s => (partialCriterion m x (fun i => J i ω) k s a : EReal)) ∅)
  exact ⟨⟨a, a.property, hbot, lt_of_le_of_lt ((ha c).trans hK) (EReal.coe_lt_top K),
      fun z hz => ha ⟨z,hz⟩⟩,
    ⟨B, fun a _ ha => hB a ((ha (-e) hcS).trans hK)⟩⟩

/-- Positive-mean iid exponential spacings satisfy this more general
arrival lemma. Their cumulative sums diverge by the strong law. -/
theorem arrivals_diverge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℕ → Ω → ℝ) (hint : Integrable (Y 0) μ)
    (hind : Pairwise (fun i j => IndepFun (Y i) (Y j) μ))
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) (hpos : 0 < ∫ ω, Y 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, Y i ω) atTop atTop := by
  filter_upwards [strong_law_ae_real Y hint hind hid] with ω hω
  have ht := hω.pos_mul_atTop hpos tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

/-- For Gumbel tails the location mark is bounded below on the compact
design support, and the log arrival diverges. -/
theorem type1_anchor (Γ v : ℕ → ℝ) (hΓ : Tendsto Γ atTop atTop)
    (B : ℝ) (hv : ∀ n, B ≤ v n) :
    ∀ᶠ n in atTop, -1 ≤ Real.log (Γ n) + v n := by
  filter_upwards [(Real.tendsto_log_atTop.comp hΓ).eventually_ge_atTop (-1-B)] with n hn
  change -1-B ≤ Real.log (Γ n) at hn
  linarith [hv n]

/-- For Fréchet tails the power of the arrival tends to zero. A common
upper bound on the design scale then puts the negative marks above the
anchor eventually. -/
theorem type2_anchor (Γ v : ℕ → ℝ) (hΓ : Tendsto Γ atTop atTop)
    (ξ B : ℝ) (hξ : 0 < ξ) (hv : ∀ n, v n ≤ B) :
    ∀ᶠ n in atTop, -1 ≤ -(Γ n ^ (-ξ)) * v n := by
  have ht : Tendsto (fun n => (Γ n ^ (-ξ)) * B) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hξ).comp hΓ).mul_const B
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hΓ.eventually_ge_atTop 0] with n hn hn'
  nlinarith [mul_le_mul_of_nonneg_left (hv n) (Real.rpow_nonneg hn' (-ξ))]

/-- Weibull marks have nonnegative response coordinates. -/
theorem type3_anchor {g v ξ : ℝ} (hg : 0 ≤ g) (hv : 0 ≤ v) :
    -1 ≤ g ^ (-ξ) * v := by
  have := mul_nonneg (Real.rpow_nonneg hg (-ξ)) hv
  linarith


/-- The exact unit exponential law in (4.7) gives nonnegative spacings
and infinitely many spacings above one. Any desired number of such
spacings gives a lower bound for all subsequent partial sums. -/
theorem unit_exponential_arrivals {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ)
    (hY : ∀ n, Measurable (Y n)) (hi : iIndepFun Y μ)
    (hlaw : ∀ n, μ.map (Y n) = expMeasure 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n+1), Y i ω) atTop atTop ∧
      ∀ n, 0 ≤ ∑ i ∈ Finset.range (n+1), Y i ω := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  have hval (t : ℝ) : (expMeasure 1).real (Iic t) =
      if 0 ≤ t then 1 - Real.exp (-t) else 0 := by
    rw [← cdf_eq_real]
    simpa [exponentialCDFReal] using exponentialCDFReal_eq (r := 1) (by norm_num) t
  have hnon : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ Y n ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_iff.mpr
    have hnull : μ (Y n ⁻¹' Iic 0) = 0 := by
      rw [← Measure.map_apply (hY n) measurableSet_Iic, hlaw n, ← measureReal_eq_zero_iff]
      simp [hval]
    exact measure_mono_null (fun ω hω => le_of_lt (lt_of_not_ge hω)) hnull
  have hp : (expMeasure 1) (Ioi 1) ≠ 0 := by
    intro h
    have h' : (expMeasure 1) (Iic 1) = 1 := (prob_compl_eq_zero_iff measurableSet_Iic).mp (by simpa using h)
    have ht : (expMeasure 1).real (Iic 1) = 1 := by simp [measureReal_def, h']
    rw [hval, if_pos (by norm_num : (0 : ℝ) ≤ 1)] at ht
    linarith [Real.exp_pos (-(1:ℝ))]
  have hvis := ae_region_visits Y (fun _ : Unit => Ioi (1 : ℝ)) hY (fun _ => measurableSet_Ioi)
    hi (fun _ => (expMeasure 1) (Ioi 1)) (fun _ => hp)
    (fun _ n => by rw [← Measure.map_apply (hY n) measurableSet_Ioi, hlaw n])
  filter_upwards [hvis, hnon] with ω hω hpos
  refine ⟨tendsto_atTop.mpr ?_, fun n => Finset.sum_nonneg fun i _ => hpos i⟩
  intro b
  obtain ⟨L, hL⟩ := exists_nat_gt b
  obtain ⟨s, hs, hc⟩ := (hω ()).exists_subset_card_eq L
  filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
  have hsum : (L : ℝ) ≤ ∑ i ∈ s, Y i ω := by
    have h := Finset.sum_le_sum (s := s) (f := fun _ => (1:ℝ)) (g := fun i => Y i ω)
      (fun i hi => le_of_lt (hs hi))
    simpa [hc] using h
  apply (hL.le.trans hsum).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hpos i)
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans hn))

/-- PJ is stated only for vectors of norm at least one. Scaling a
nonzero vector to norm one yields the homogeneous version. -/
theorem pj_homogeneous {E D I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : E →ₗ[ℝ] ℝ) (e : E) (he : ‖e‖ = 1) (hme : m e = 1)
    (eval : D → E →ₗ[ℝ] ℝ) (R : I → Set D) (δ : ℝ)
    (h : ∀ z, 1 ≤ ‖z‖ → 0 ≤ m z → ∃ j, ∀ d ∈ R j, δ * ‖z‖ < eval d z) :
    ∀ z, 0 ≤ m z → ∃ j, ∀ d ∈ R j, δ * ‖z‖ ≤ eval d z := by
  intro z hz
  by_cases h0 : z = 0
  · obtain ⟨j, _⟩ := h e he.ge (by rw [hme]; norm_num)
    exact ⟨j, fun _ _ => by simp [h0]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le), hp.ne']
  have hm : 0 ≤ m v := by simpa [v] using mul_nonneg (inv_nonneg.mpr hp.le) hz
  obtain ⟨j,hj⟩ := h v hv.ge hm
  refine ⟨j, fun d hd => ?_⟩
  have h₁ := hj d hd
  rw [hv, mul_one] at h₁
  change δ < eval d (‖z‖⁻¹ • z) at h₁
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul] at h₁
  exact ((lt_div_iff₀ hp).mp h₁).le

/-- The three response marks appearing in (4.6). -/
inductive MarkForm where
  | gumbel
  | frechet (ξ : ℝ) (hξ : 0 < ξ)
  | weibull (ξ : ℝ) (hξ : ξ < 0)

def MarkForm.value : MarkForm → ℝ → ℝ → ℝ
  | .gumbel, g, v => Real.log g + v
  | .frechet ξ _, g, v => -(g ^ (-ξ)) * v
  | .weibull ξ _, g, v => g ^ (-ξ) * v

/-- A continuous mark on the compact design support is bounded. For
each of the three forms in (4.6) this yields the anchor condition in
`ae_finite_minimizers`. Only the Weibull case needs a nonnegative
scale here. -/
theorem canonical_anchor {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (t : MarkForm) (g : D → ℝ) (hg : Continuous g)
    (hscale : ∀ ξ (h : ξ < 0), t = .weibull ξ h → ∀ d, 0 ≤ g d)
    (X : ℕ → D) (Γ : ℕ → ℝ) (hΓ : Tendsto Γ atTop atTop) (hpos : ∀ n, 0 ≤ Γ n) :
    ∀ᶠ n in atTop, -1 ≤ t.value (Γ n) (g (X n)) := by
  cases t with
  | gumbel =>
    obtain ⟨B, hB⟩ := isCompact_univ.bddBelow_image hg.continuousOn
    exact type1_anchor Γ _ hΓ B (fun n => hB (Set.mem_image_of_mem _ (Set.mem_univ (X n))))
  | frechet ξ hξ =>
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hg.continuousOn
    exact type2_anchor Γ _ hΓ ξ B hξ (fun n => hB (Set.mem_image_of_mem _ (Set.mem_univ (X n))))
  | weibull ξ hξ =>
    exact Eventually.of_forall fun n => type3_anchor (hpos n) (hscale ξ hξ rfl (X n))


/-- The parameter domain in Theorem 4.1 is a closed intersection of
half-spaces for Fréchet tails and the whole space for the other types. -/
def MarkForm.domain {E D : Type*} (t : MarkForm) (eval : D → E → ℝ) : Set E :=
  match t with
  | .frechet _ _ => {z | ∀ d, eval d z ≤ 0}
  | _ => Set.univ

/-- Lemma 9.7 for the three canonical Poisson marks. The compact type
`D` is the covariate support, `eval d z` represents the linear predictor
`d'z`, and `m` is the mean predictor, the first coordinate under R2.
In Fréchet models we minimize over the closed domain specified in (4.9).
Every conclusion holds simultaneously for all minimizers on that domain. -/
theorem lemma_9_7
    {Ω D I E : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [TopologicalSpace D] [CompactSpace D] [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → D) (R : I → Set D) (hmX : ∀ n, Measurable (X n))
    (hR : ∀ j, MeasurableSet (R j)) (hind : iIndepFun X μ)
    (p : I → ℝ≥0∞) (hp : ∀ j, p j ≠ 0) (hmass : ∀ j n, μ (X n ⁻¹' R j) = p j)
    (m : E →L[ℝ] ℝ) (e : E) (he : ‖e‖ = 1) (hme : m e = 1) (hm : ∀ z, m z ≤ ‖z‖)
    (eval : D → E →L[ℝ] ℝ) (hx : ∀ d, eval d e = 1)
    (δ k : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (hPJ : ∀ z, 1 ≤ ‖z‖ → 0 ≤ m z → ∃ j, ∀ d ∈ R j, δ * ‖z‖ < eval d z)
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n)) (hi : iIndepFun Y μ)
    (hlaw : ∀ n, μ.map (Y n) = expMeasure 1)
    (t : MarkForm) (g : D → ℝ) (hg : Continuous g)
    (hscale : ∀ ξ (h : ξ < 0), t = .weibull ξ h → ∀ d, 0 ≤ g d) :
    ∀ᵐ ω ∂μ, finiteMinimizers (t.domain (fun d => eval d))
      (criterion m (fun i => eval (X i ω))
        (fun n => t.value (∑ i ∈ Finset.range (n+1), Y i ω) (g (X n ω))) k) := by
  have hdom : IsClosed (t.domain (fun d => eval d)) := by
    cases t with
    | frechet ξ hξ =>
      change IsClosed {z | ∀ d, eval d z ≤ 0}
      rw [show {z | ∀ d, eval d z ≤ 0} = ⋂ d, {z | eval d z ≤ 0} by ext; simp]
      exact isClosed_iInter fun d => isClosed_le (eval d).continuous continuous_const
    | _ => exact isClosed_univ
  have hanchor : -e ∈ t.domain (fun d => eval d) := by
    cases t with
    | frechet ξ hξ =>
      change ∀ d, eval d (-e) ≤ 0
      intro d
      simp [hx]
    | _ => exact Set.mem_univ _
  apply ae_finite_minimizers X R hmX hR hind p hp hmass m e he hme hm eval hx δ k hδ hk
    (pj_homogeneous m.toLinearMap e he hme (fun d => (eval d).toLinearMap) R δ hPJ)
    _ hdom hanchor
  filter_upwards [unit_exponential_arrivals Y hY hi hlaw] with ω hw
  exact canonical_anchor t g hg hscale (fun n => X n ω) _ hw.1 hw.2


end

end ExtremalQR.Tightness
