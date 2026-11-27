import MarkedTarget
import IntervalPaths
import GridOuter

/-! A fixed bounded mark times a threshold indicator defines a process with
sample paths in the space of all bounded functions on [0,1]. Even if the
process is not Borel measurable in the supremum norm, its upper and lower
expectations have the same continuous Gaussian limit. -/
open Set Filter MeasureTheory ProbabilityTheory
open DRSelection.GaussianDyadic DRSelection.Bootstrap DRSelection.IntervalPaths
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace DRSelection.Empirical
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
variable (μ : Measure S) [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The empirical process as a bounded path, with no continuity assertion
about its dependence on the wage threshold. -/
noncomputable def markedPath (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) (Z : ℕ → Ω → S) (n : ℕ) (w : Ω) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun t : Time => threshold μ Y mark Z n w t.val.val) (n*(2*M)/Real.sqrt n) (fun t => by
      change |(∑ i ∈ Finset.range n, centeredCell μ (Y ⁻¹' Iic t.val.val) mark (Z i w))/Real.sqrt n| ≤ _
      rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      have b := (singleMoments μ (Y ⁻¹' Iic t.val.val) (hY measurableSet_Iic) mark hm hM hb).1
      exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => b (Z i w))).trans_eq (by simp))

theorem path_grid_approx (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M L : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) (hL : 0<L)
    (strips : ∀ a b : ℝ, 0≤a → a≤b → b≤1 → μ.real (Y ⁻¹' Ioc a b) ≤ L*(b-a))
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, P.real
      {w | δ ≤ dist (project m (markedPath μ Y mark hY hm hM hb Z n w))
        (markedPath μ Y mark hY hm hM hb Z n w)} < η := by
  have hhalf := half_pos hδ
  have h := uniform_grid_negligible μ Y mark hY hm hM hb hL strips Z hZ indep law hhalf hη
  filter_upwards [(Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (32:ℕ))).eventually h] with m hm'
  filter_upwards [hm'] with n hn
  refine lt_of_le_of_lt (measureReal_mono (μ:=P) ?_) hn
  intro w hw
  let f := markedPath μ Y mark hY hm hM hb Z n w
  have hd : δ/2 < dist f (project m f) := by
    change δ ≤ dist (project m f) f at hw
    linarith [dist_comm f (project m f)]
  obtain ⟨t,ht⟩ := (grid_error_exceeds_iff (node m) (cell m) f hhalf.le).mp hd
  change δ/2 < |threshold μ Y mark Z n w t.val.val - threshold μ Y mark Z n w (node m (cell m t)).val.val| at ht
  rcases cell_cover m t with he|⟨j,he,hy,hz⟩
  · rw [he,sub_self,abs_zero] at ht; linarith
  · rw [he] at ht
    refine ⟨j.val,j.isLt,t.val.val,?_,?_⟩
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using (show t.val.val ∈
        Icc ((j.val:ℝ)/(32:ℝ)^m) (((j.val:ℝ)+1)/(32:ℝ)^m) from ⟨hy,hz.le⟩)
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ht

/-- Hoffmann–Jørgensen convergence in the sup norm follows from iid
sampling and boundedness of the mark, once the continuous target's specified
grid marginals are identified with the one-observation covariance law. -/
theorem marked_threshold_hj (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M L : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) (hL : 0<L)
    (strips : ∀ a b : ℝ, 0≤a → a≤b → b≤1 → μ.real (Y ⁻¹' Ioc a b) ≤ L*(b-a))
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) (ν : ProbabilityMeasure C(Interval,ℝ))
    (matchGrid : ∀ m, (ν : Measure C(Interval,ℝ)).map (fun z j => z (node m j).val) =
      (markedGridGaussian μ Y mark hY hm hM hb (fun j => (node m j).val.val) : Measure _))
    (test : Path →ᵇ ℝ) :
    Tendsto (fun n => DRSelection.OuterWeak.upper P (fun w => test (markedPath μ Y mark hY hm hM hb Z n w)))
      atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) ∧
    Tendsto (fun n => DRSelection.OuterWeak.lower P (fun w => test (markedPath μ Y mark hY hm hM hb Z n w)))
      atTop (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) := by
  let K := fun m => 32^m+1
  let pts := fun m (j : Fin (K m)) => (node m j).val.val
  let Ypath := markedPath μ Y mark hY hm hM hb Z
  have hread (m : ℕ) : Measurable (readGrid (node m)) := (readGrid_lipschitz _).continuous.measurable
  have hsample (m n : ℕ) : Measurable (readGrid (node m) ∘ Ypath n) :=
    measurable_threshold_grid μ Y mark hY hm Z hZ (pts m) n
  let νpath := ν.map measurable_embed.aemeasurable
  apply DRSelection.OuterWeak.hj_from_finite_grids
    (fun _ => ⟨P,inferInstance⟩) Ypath νpath K (fun m => readGrid (node m)) (fun m => extendGrid (cell m))
    hread (fun m => (extendGrid_lipschitz _).continuous) hsample _ _ _ test
  · intro m
    have hν : νpath.map (hread m).aemeasurable = markedGridGaussian μ Y mark hY hm hM hb (pts m) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (Measure.map_map (hread m) measurable_embed).trans (matchGrid m)
    rw [hν]
    exact marked_threshold_grid_clt μ Y mark hY hm hM hb Z hZ indep law (pts m)
  · have hr := (continuous_embed.measurableEmbedding isometry_embed.injective).measurableSet_range
    filter_upwards [ae_map_mem_range embed hr (ν : Measure C(Interval,ℝ))] with z hz
    obtain ⟨g,rfl⟩ := hz
    exact target_grid_tendsto g
  · intro δ η hδ hη
    exact path_grid_approx μ Y mark hY hm hM hb hL strips Z hZ indep law hδ hη

/-- The functional central limit theorem for an iid bounded marked threshold
process. Its tight continuous Gaussian target has every finite-dimensional
law prescribed by the centered marked observations. The upper and lower
expectations agree asymptotically for every bounded continuous path test. -/
theorem marked_threshold_fclt (Y mark : S → ℝ) (hY : Measurable Y) (hm : Measurable mark)
    {M L : ℝ} (hM : 0≤M) (hb : ∀ s, |mark s|≤M) (hL : 0<L)
    (strips : ∀ a b : ℝ, 0≤a → a≤b → b≤1 → μ.real (Y ⁻¹' Ioc a b) ≤ L*(b-a))
    (Z : ℕ → Ω → S) (hZ : ∀ i, Measurable (Z i)) (indep : iIndepFun Z P)
    (law : ∀ i, P.map (Z i) = μ) :
    ∃ ν : ProbabilityMeasure C(Interval,ℝ), IsTightMeasureSet {(ν : Measure C(Interval,ℝ))} ∧
      (∀ (k : ℕ) (t : Fin k → Interval),
        (ν : Measure C(Interval,ℝ)).map (fun z j => z (t j)) =
          (markedGridGaussian μ Y mark hY hm hM hb (fun j => (t j : ℝ)) : Measure _)) ∧
      ∀ test : Path →ᵇ ℝ,
        Tendsto (fun n => DRSelection.OuterWeak.upper P
          (fun w => test (markedPath μ Y mark hY hm hM hb Z n w))) atTop
          (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) ∧
        Tendsto (fun n => DRSelection.OuterWeak.lower P
          (fun w => test (markedPath μ Y mark hY hm hM hb Z n w))) atTop
          (𝓝 (∫ z, test z ∂(ν : Measure C(Interval,ℝ)).map embed)) := by
  obtain ⟨ν,tight,marg⟩ := DRSelection.MarkedLimit.marked_target μ Y mark hY hm hM hb strips
  exact ⟨ν,tight,marg,marked_threshold_hj μ Y mark hY hm hM hb hL strips Z hZ indep law ν
    (fun m => marg _ (fun j => (node m j).val))⟩

end DRSelection.Empirical
