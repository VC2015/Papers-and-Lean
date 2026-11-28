import ExtremalQR.CanonicalUnionVoid
import ExtremalQR.RegressionOccupancy
import ExtremalQR.VoidPatterns

/-! Every statistic of a fixed finite grid of empty response-mark rectangles
has the same limiting expectation as on the actual marked arrival process.
The shared process matters for joint regression quantiles. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

theorem regression_void_grid {Ω Ω' D ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D]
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
    let empty := fun n j => chunkVoid (fun i => Z i ⁻¹' (b j).region (cut n)) 0 n
    let atom := fun i w => (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)
    let emptyLimit := fun j => {w | ∀ i, atom i w ∉ (b j).region A.shape}
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ J : Finset ι, MeyerConditions P (fun n i => Z i ⁻¹' (⋃ j ∈ J, (b j).region (cut n))))) →
    ∀ f : Finset ι → ℝ, Tendsto (fun n => ∫ w, f (voidSet (empty n) w) ∂P) atTop
      (𝓝 (∫ w, f (voidSet emptyLimit w) ∂ R)) := by
  intro cut empty atom emptyLimit sampling f
  apply void_grid_limit P R empty emptyLimit _ _ _ f
  · intro n j
    exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (marg (0+i)).measurable (((b j).rows cut).meas n)).compl
  · intro j
    have matom (i) : Measurable (atom i) := by
      have mtime : Measurable (fun w => markedArrivalTime (fun j => Y j w) (i+1)) :=
        Finset.measurable_sum _ fun j _ => (mY j).fst
      exact (A.continuous.measurable.comp ((mtime.div (mK.comp (mY i).snd)).log)).prodMk (mY i).snd
    have mb := ((b j).rows (fun _ => A.shape)).meas 0
    change MeasurableSet {w | ∀ i, atom i w ∉ (b j).region A.shape}
    exact MeasurableSet.iInter (fun i => (mb.preimage (matom i)).compl) |>.congr (by ext w; simp)
  · intro J
    have target := canonical_union_void R μ Y mY indY law K mK pK H
      (fun x => (le_abs_self _).trans (bounded x)) A.shape A.mono J b (fun _ _ _ _ h => disjoint h)
    have sets : {w | ∀ i ∈ J, w ∈ emptyLimit i} = {w | ∀ i, atom i w ∉ ⋃ j ∈ J, (b j).region A.shape} := by
      ext w
      simp only [emptyLimit,mem_setOf_eq,mem_iUnion,not_exists]
      aesop
    rw [sets,target]
    have lim := regression_marked_occupancy P ν Z marg μ G mG conditional A r q hq K H bounded r1
      b disjoint sampling J ∅ (by simp)
    simpa [empty,cut] using lim

end
end ExtremalQR.PointProcess
