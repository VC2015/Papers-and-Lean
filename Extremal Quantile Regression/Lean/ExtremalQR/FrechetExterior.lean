import ExtremalQR.StationaryExterior
import ExtremalQR.MarkedTailChart

/-! The full exterior calculation in Section 9.3 for stationary strongly
mixing observations. R1 gives both the positive region and the bound on
the expected number of observations below the cutoff. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles

theorem frechet_stationary_exterior {Ω D : Type*} [MeasurableSpace Ω]
    [TopologicalSpace D] [CompactSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (μ : Measure D) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (α : ℕ → ℝ) (decay : Tendsto α atTop (𝓝 0))
    (mix : ∀ k g, ∀ U, MeasurableSet[observationField Z (Iic k)] U →
      ∀ V, MeasurableSet[observationField Z (Ici (k+g))] V →
        |P.real (U ∩ V) - P.real U * P.real V| ≤ α g)
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {F : ℝ → ℝ} (r : Reference .negInf F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (ξ : ℝ) (hξ : 0 < ξ) (domain : ∀ c : ℝ, 0 < c →
      Tendsto (fun z => F (c*z)/F z) atBot (𝓝 (c ^ (-1/ξ))))
    (K : D → ℝ) (cK : Continuous K) (pK : ∀ x, 0 < K x)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K atBot)
    (v : D → ℝ) (cv : Continuous v) (outside : ∃ x, 0 < v x)
    (δ : ℝ) (hd : 0 < δ) (τ : ℕ → ℝ) (k : ℝ)
    (rank : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop (𝓝 k)) (b : ℝ) :
    Tendsto (fun n => P.real {w | -τ n*(∑ i ∈ Finset.range n, v (Z i w).2) +
      ∑ i ∈ Finset.range n, cutHinge δ ((-1/q n)*(Z i w).1) (v (Z i w).2) ≤ b})
      atTop (𝓝 0) := by
  obtain ⟨x,hx⟩ := outside
  let ε := v x / 2
  have he : 0 < ε := half_pos hx
  let B := {y | ε < v y}
  have op : IsOpen B := isOpen_lt continuous_const cv
  have positive := op.measure_pos μ ⟨x,show v x/2 < v x by linarith⟩
  obtain ⟨H,hH⟩ := (isCompact_univ.image cK.abs).bddAbove
  have bound (y) : |K y| ≤ H := hH ⟨y,mem_univ _,rfl⟩
  let I := fun B : Set D => δ ^ (-1/ξ) * ∫ y in B, K y ∂μ
  have rate := frechet_marked_intensity ν μ G mG conditional r q hq ξ hξ domain K H bound r1 δ hd
  have integ : Integrable K (μ.restrict B) := (integrable_const H).mono' cK.measurable.aestronglyMeasurable
    (.of_forall bound)
  have pos : 0 < I B := by
    apply mul_pos (Real.rpow_pos_of_pos hd _)
    apply (integral_pos_iff_support_of_nonneg (fun y => (pK y).le) integ).mpr
    have supp : Function.support K = univ := Set.eq_univ_of_forall (fun y => (pK y).ne')
    rwa [supp,Measure.restrict_apply_univ]
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  have qt : Tendsto q atTop atBot := quantileToEndpoint r hp hq
  have qneg := qt.eventually_lt_atBot 0
  have a0 : Tendsto (fun n => -1/q n) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp qt)
  have mass : 0 < ν.real {y : ℝ × D | y.1 ≤ 0 ∧ ε ≤ v y.2} := by
    obtain ⟨n,hn,neg⟩ := (((rate B op.measurableSet).eventually_const_lt pos).and qneg).exists
    apply lt_of_lt_of_le (pos_of_mul_pos_right hn (Nat.cast_nonneg n))
    apply measureReal_mono _ (measure_ne_top ν _)
    intro y hy
    exact ⟨hy.1.trans (mul_nonpos_of_nonneg_of_nonpos hd.le neg.le),(show ε < v y.2 from hy.2).le⟩
  obtain ⟨V,hV⟩ := (isCompact_univ.image cv.abs).bddAbove
  have vb (y) : |v y| ≤ V := hV ⟨y,mem_univ _,rfl⟩
  apply stationary_exterior_criterion P ν Z marg α decay mix Prod.fst (fun y => v y.2)
    measurable_fst (cv.measurable.comp measurable_snd) hd he mass _ a0
    (qneg.mono fun n hn => (div_pos_of_neg_of_neg (by norm_num) hn).le)
    V ((abs_nonneg _).trans (vb x)) (fun y => vb y.2) (I univ+1) _ τ k rank b
  filter_upwards [(rate univ MeasurableSet.univ).eventually_lt_const (show I univ < I univ+1 by linarith),
    qneg] with n hn neg
  apply le_trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)) hn.le
  apply measureReal_mono _ (measure_ne_top ν _)
  intro y hy
  change (-1/q n)*y.1 < -δ at hy
  refine ⟨?_,mem_univ _⟩
  have coeff : 0 < -1/q n := div_pos_of_neg_of_neg (by norm_num) neg
  have eq : (-1/q n)*(δ*q n) = -δ := by field_simp [neg.ne]
  change y.1 ≤ δ*q n
  exact (lt_of_mul_lt_mul_left (hy.trans_eq eq.symm) coeff.le).le

end ExtremalQR.Extreme
