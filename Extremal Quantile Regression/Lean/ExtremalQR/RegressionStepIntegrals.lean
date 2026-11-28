import ExtremalQR.RegressionBandCounts

/-! Step functions on disjoint normalized response and design rectangles
can be integrated jointly against the empirical and canonical processes.
The canonical integral sums all arrivals in (4.6). -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

def bandStep {D ι V : Type*} [MeasurableSpace D] [Fintype ι] [AddCommMonoid V]
    (b : ι → MarkedBand D) (shape : ℝ → ℝ) (v : ι → V) (z : ℝ × D) : V :=
  ∑ j, ((b j).region shape).indicator (fun _ => v j) z

theorem full_arrival_step {Ω D ι V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype ι] [NormedAddCommGroup V] (R : Measure Ω) [IsProbabilityMeasure R]
    (μ : Measure D) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ)
    (K : D → ℝ) (pK : ∀ x, 0 < K x) (H : ℝ) (bound : ∀ x, K x ≤ H)
    (shape : ℝ → ℝ) (mono : StrictMono shape) (b : ι → MarkedBand D) (v : ι → V) :
    let T := bandHorizon H b
    ∀ᵐ w ∂ R, (∑ j, stoppedCount (arrivalBand (b j) K) T (fun i => Y i w) • v j) =
      ∑' i, bandStep b shape v (shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2) := by
  classical
  intro T
  let g := fun (t : ℝ) x => ∑ j, (arrivalBand (b j) K).indicator (fun _ => v j) (t,x)
  have cap (j) (x) : K x*Real.exp (b j).hi ≤ T := by
    have le := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => (Real.exp_pos (b i).hi).le)
      (Finset.mem_univ j)
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity : 0 ≤ max H 0+1)
    · linarith [(bound x).trans (le_max_left H 0)]
    · linarith
  have off (t) (ht : T < t) (x) : g t x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact indicator_of_not_mem (fun h => (not_le_of_gt ht) (h.2.2.trans (cap j x))) _
  filter_upwards [marked_arrival_paths R μ Y mY ind law] with w hw
  let z := fun i => Y i w
  let obs := fun i (_ : Unit) => (markedArrivalTime z (i+1),(z i).2)
  let N := windowSize (fun i => markedArrivalTime z (i+1)) T
  have eq := windowSum_cells obs (fun j => arrivalBand (b j) K) v ((),N)
  change stoppedArrivalSum g T z = _ at eq
  change (∑ j, windowCount obs (arrivalBand (b j) K) ((),N) • v j) = _
  rw [← eq,stopped_eq_infinite g T z (fun i => (hw.1 i).le) (hw.2.eventually_gt_atTop T).exists off]
  apply tsum_congr
  intro i
  have pos : 0 < markedArrivalTime z (i+1) := by
    rw [markedArrivalTime,Finset.sum_range_succ]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => (hw.1 j).le) (hw.1 i)
  apply Finset.sum_congr rfl
  intro j _
  simp only [Set.indicator_apply,in_arrivalBand (b j) K pK shape mono _ pos]
  rfl

theorem regression_step_integrals_of_void {Ω Ω' D ι V : Type*} [NormedAddCommGroup V] [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D]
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
    let eligible := fun a => ∃ j d w, a = (b j).leaf d w
    (∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, eligible (a i)) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), Tendsto (fun n => P.real (chunkVoid
          (fun i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))) 0 n)) atTop
          (𝓝 (Real.exp (-(∑ j ∈ S, (a j).mass μ K))))) →
    ∀ (v : ι → V) (f : V → ℝ) (M : ℝ), (∀ z, |f z| ≤ M) →
    Tendsto (fun n => ∫ w, f (∑ i ∈ Finset.range n, bandStep b A.shape v (norm n (Z i w))) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, bandStep b A.shape v
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro cut norm eligible sampling v f M hf
  have lim := regression_band_counts_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 b disjoint mK pK
    R Y mY indY law sampling (fun c => f (∑ j, c j • v j)) M (fun c => hf _)
  have eq := full_arrival_step R μ Y mY indY law K pK H (fun x => (le_abs_self _).trans (bounded x)) A.shape A.mono b v
  rw [← integral_congr_ae (eq.mono (fun _ h => congrArg f h))]
  apply lim.congr
  intro n
  apply integral_congr_ae
  exact .of_forall fun w => congrArg f (windowSum_cells (fun i => norm n ∘ Z i) (fun j => (b j).region A.shape) v (w,n)).symm

theorem regression_step_integrals {Ω Ω' D ι V : Type*} [NormedAddCommGroup V] [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D]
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
    let eligible := fun a => ∃ j d w, a = (b j).leaf d w
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, eligible (a i)) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), MeyerConditions P
          (fun n i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))))) →
    ∀ (v : ι → V) (f : V → ℝ) (M : ℝ), (∀ z, |f z| ≤ M) →
    Tendsto (fun n => ∫ w, f (∑ i ∈ Finset.range n, bandStep b A.shape v (norm n (Z i w))) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, bandStep b A.shape v
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro cut norm eligible sampling
  apply regression_step_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 b disjoint mK pK R Y mY indY law 
  intro m a ok dis S
  exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
    (fun _ _ _ _ ne => dis ne) (sampling.imp_right fun hs => ⟨hs.1,hs.2 m a ok dis S⟩)

end
end ExtremalQR.PointProcess
