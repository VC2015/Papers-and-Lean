import ExtremalQR.BandCountLimit
import ExtremalQR.RegressionVoidGrid

/-! Joint count convergence on the normalized response rectangles, under
the sampling clauses of Theorem 4.1. The limit uses the actual exponential
spacings and marks. All cells share a single stopping horizon. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

def bandHorizon {D ι : Type*} [MeasurableSpace D] [Fintype ι] (H : ℝ) (b : ι → MarkedBand D) : ℝ :=
  (max H 0+1)*(1+∑ j, Real.exp (b j).hi)

set_option maxHeartbeats 500000 in
theorem regression_band_counts_of_void {Ω Ω' D ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (b : ι → MarkedBand D) (disjoint : Pairwise fun i j => Disjoint ((b i).region A.shape) ((b j).region A.shape))
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    let T := bandHorizon H b
    let eligible := fun a => ∃ j d w, a = (b j).leaf d w
    (∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, eligible (a i)) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), Tendsto (fun n => P.real (chunkVoid
          (fun i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))) 0 n)) atTop
          (𝓝 (Real.exp (-(∑ j ∈ S, (a j).mass μ K))))) →
    ∀ (f : (ι → ℕ) → ℝ) (M : ℝ), (∀ v, |f v| ≤ M) →
    Tendsto (fun n => ∫ w, f (fun j => windowCount (fun i => norm n ∘ Z i)
      ((b j).region A.shape) (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (fun j => stoppedCount (arrivalBand (b j) K) T (fun i => Y i w)) ∂ R)) := by
  classical
  intro cut norm T eligible sampling f M hf
  let X := fun n (a : MarkedBand D) w => windowCount (fun i => norm n ∘ Z i) (a.region A.shape) (w,n)
  let C := fun (a : MarkedBand D) w => stoppedCount (arrivalBand a K) T (fun i => Y i w)
  have mnorm (n) : Measurable (norm n) :=
    ((measurable_fst.sub_const _).div_const _).prodMk measurable_snd
  have mobs (n i) : Measurable (norm n ∘ Z i) := (mnorm n).comp (marg i).measurable
  have mr (a : MarkedBand D) : MeasurableSet (a.region A.shape) := (a.rows (fun _ => A.shape)).meas 0
  have mA (a : MarkedBand D) : MeasurableSet (arrivalBand a K) :=
    measurable_markedSlab a.measurable_marks (mK.mul_const _) (mK.mul_const _)
  have hT : 0 < T := by dsimp [T,bandHorizon]; positivity
  have cap (a : MarkedBand D) (ok : eligible a) (x) (_ : x ∈ a.marks) : K x*Real.exp a.hi ≤ T := by
    obtain ⟨j,d,v,rfl⟩ := ok
    have le := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => (Real.exp_pos (b i).hi).le)
      (Finset.mem_univ j)
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity : 0 ≤ max H 0+1)
    · linarith [((le_abs_self _).trans (bounded x)).trans (le_max_left H 0)]
    · linarith [Real.exp_le_exp.mpr ((b j).leaf_bounds d v).1]
  have hp : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop (0:ℕ)).mono (fun n hn => inv_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn))⟩
  have pos := (A.atQuantile r hp hq).scale_pos
  obtain ⟨endpoint,_⟩ := domain_marked_union ν μ G mG conditional A r q hq K H bounded r1
    (∅ : Finset ι) b (fun _ hi => by simp at hi)
  apply band_counts_from_grids P R μ K A.shape A.mono b disjoint eligible
    (fun j d w => ⟨j,d,w,rfl⟩) X C _ _ _ _ _ _ _ _ f M hf
  · intro j d n w
    obtain ⟨cover,sep⟩ := (b j).leaf_partition A.shape A.mono.monotone d
    have h := windowCount_union (fun i => norm n ∘ Z i) (fun v => ((b j).leaf d v).region A.shape) sep Finset.univ (w,n)
    simpa only [Finset.mem_univ, iUnion_true,cover] using h.symm
  · intro j d w
    obtain ⟨cover,sep⟩ := arrivalBand_leaf_partition (b j) K pK A.shape A.mono d
    have h := stoppedCount_union (fun v => arrivalBand ((b j).leaf d v) K) sep Finset.univ T (fun i => Y i w)
    simpa only [Finset.mem_univ,iUnion_true,cover] using h.symm
  · intro a n
    exact (measurable_windowCount (mobs n) (mr a)).comp (measurable_id.prodMk measurable_const)
  · exact fun a => measurable_stoppedCount (mA a) T Y mY
  · exact fun a n => integrable_fixed_count P (mobs n) (mr a) n
  · intro a _
    have order : ∀ᶠ n in atTop, Monotone (cut n) :=
      pos.mono fun n hn _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left (A.mono.monotone h) hn.le) _
    apply (a.rate ν μ K cut order endpoint).congr'
    filter_upwards [pos] with n hn
    have eq := a.region_affine A.shape (A.center (q n)) (A.scale (q n)) hn
    have marg' (i) : P.real ((norm n ∘ Z i) ⁻¹' a.region A.shape) = ν.real (a.region (cut n)) := by
      rw [show a.region (cut n) = norm n ⁻¹' a.region A.shape from eq]
      exact congrArg ENNReal.toReal ((marg i).measure_preimage ((mnorm n (mr a)).nullMeasurableSet))
    exact (mean_fixed_windowCount P (mobs n) (mr a) marg' n).symm
  · exact fun a ok => band_count_moments R μ Y mY indY law K mK pK T hT a (cap a ok)
  · intro m a ok dis S
    have joint := sampling m a ok dis S
    have limit := canonical_union_void R μ Y mY indY law K mK pK H
      (fun x => (le_abs_self _).trans (bounded x)) A.shape A.mono S a (fun _ _ _ _ ne => dis ne)
    have eq : R.real {w | ∀ i ∈ S, C (a i) w = 0} = Real.exp (-(∑ i ∈ S, (a i).mass μ K)) := by
      rw [← limit]
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [ae_all_iff.mpr (fun i => stopped_band_void R μ Y mY indY law K pK A.shape A.mono
        T (a i) (cap _ (ok i)))] with w hw
      apply propext
      change (∀ i ∈ S, C (a i) w = 0) ↔ _
      simp only [C,hw,mem_setOf_eq,mem_iUnion,not_exists]
      constructor
      · intro hh j i hi; exact hh i hi j
      · intro hh i hi j; exact hh j i hi
    rw [eq]
    apply joint.congr'
    filter_upwards [pos] with n hn
    apply congrArg P.real
    ext w
    have e (i) : (a i).region (cut n) = norm n ⁻¹' (a i).region A.shape :=
      (a i).region_affine A.shape _ _ hn
    change w ∈ chunkVoid _ 0 n ↔ ∀ i ∈ S, w ∈ {w | windowCount _ ((a i).region A.shape) (w,n) = 0}
    simp only [e,fixed_window_no_hits,chunkVoid,Nat.zero_add,mem_compl_iff,mem_iUnion,mem_iInter,
      mem_preimage,not_exists,Function.comp_apply]
    constructor
    · intro hh j hj i hi; exact hh i hi j hj
    · intro hh i hi j hj; exact hh j hj i hi


theorem regression_band_counts {Ω Ω' D ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure (ℝ × D)) [IsProbabilityMeasure ν]
    (Z : ℕ → Ω → ℝ × D) (marg : ∀ i, MeasurePreserving (Z i) P ν)
    (μ : Measure D) [IsProbabilityMeasure μ]
    (G : D → ℝ → ℝ) (mG : ∀ t, Measurable (fun x => G x t))
    (conditional : ∀ t B, MeasurableSet B →
      ν.real (Iic t ×ˢ B) = ∫ x in B, G x t ∂μ)
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (r : Reference e F) (q : ℕ → ℝ)
    (hq : ∀ᶠ n : ℕ in atTop, QuantileCut F (n:ℝ)⁻¹ (q n))
    (K : D → ℝ) (H : ℝ) (bounded : ∀ x, |K x| ≤ H)
    (r1 : TendstoUniformly (fun z x => G x z/F z) K e.filter)
    (b : ι → MarkedBand D) (disjoint : Pairwise fun i j => Disjoint ((b i).region A.shape) ((b j).region A.shape))
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    let T := bandHorizon H b
    let eligible := fun a => ∃ j d w, a = (b j).leaf d w
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, eligible (a i)) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), MeyerConditions P
          (fun n i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))))) →
    ∀ (f : (ι → ℕ) → ℝ) (M : ℝ), (∀ v, |f v| ≤ M) →
    Tendsto (fun n => ∫ w, f (fun j => windowCount (fun i => norm n ∘ Z i)
      ((b j).region A.shape) (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (fun j => stoppedCount (arrivalBand (b j) K) T (fun i => Y i w)) ∂ R)) := by
  intro cut norm T eligible sampling
  apply regression_band_counts_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 b disjoint mK pK R Y mY indY law 
  intro m a ok dis S
  exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
    (fun _ _ _ _ ne => dis ne) (sampling.imp_right fun hs => ⟨hs.1,hs.2 m a ok dis S⟩)

end
end ExtremalQR.PointProcess
