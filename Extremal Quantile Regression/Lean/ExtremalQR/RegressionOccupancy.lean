import ExtremalQR.RegressionUnionVoid

/-! The joint law of the empty and occupied marked cells is a finite
probability calculation once void limits hold for their unions. -/
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical
namespace ExtremalQR.PointProcess
open Classification Inversion TailQuantiles
noncomputable section

/-- Compute the limiting probability of a specified occupancy pattern
from the void exponents of all finite subsets. -/
theorem occupancy_pattern_of_exponents {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → ι → Set Ω)
    (meas : ∀ n i, MeasurableSet (E n i)) (m : ι → ℝ)
    (void : ∀ s : Finset ι, Tendsto (fun n => P.real {w | ∀ i ∈ s, w ∈ E n i})
      atTop (𝓝 (Real.exp (-(∑ i ∈ s, m i)))))
    (s t : Finset ι) (dis : Disjoint s t) :
    Tendsto (fun n => P.real {w | (∀ i ∈ s, w ∈ E n i) ∧ (∀ i ∈ t, w ∉ E n i)}) atTop
      (𝓝 (Real.exp (-(∑ i ∈ s, m i)) * ∏ i ∈ t, (1-Real.exp (-m i)))) := by
  classical
  let pat := fun n (a b : Finset ι) => {w | (∀ i ∈ a, w ∈ E n i) ∧ (∀ i ∈ b, w ∉ E n i)}
  have mp (n a b) : MeasurableSet (pat n a b) :=
    (MeasurableSet.biInter a.countable_toSet (fun j _ => meas n j)).inter
      (MeasurableSet.biInter b.countable_toSet (fun j _ => (meas n j).compl)) |>.congr
      (by ext w; simp [pat])
  change Tendsto (fun n => P.real (pat n s t)) _ _
  induction t using Finset.induction_on generalizing s with
  | empty => simpa [pat] using void s
  | @insert i t hi ih =>
    have ds : Disjoint s t := dis.mono_right (Finset.subset_insert _ _)
    have hsi : i ∉ s := fun h => Finset.disjoint_left.mp dis h (Finset.mem_insert_self _ _)
    have di : Disjoint (insert i s) t := Finset.disjoint_insert_left.mpr ⟨hi,ds⟩
    have lim := (ih s ds).sub (ih (insert i s) di)
    rw [Finset.sum_insert hsi,neg_add,Real.exp_add] at lim
    rw [Finset.prod_insert hi]
    convert lim.congr (fun n => show P.real (pat n s t)-P.real (pat n (insert i s) t) =
        P.real (pat n s (insert i t)) from ?_) using 1
    · ring_nf
    · have sub : pat n (insert i s) t ⊆ pat n s t :=
        fun w hw => ⟨fun j hj => hw.1 j (Finset.mem_insert_of_mem hj),hw.2⟩
      rw [← measureReal_diff sub (mp n _ _) (measure_ne_top P _)]
      apply congrArg P.real
      ext w
      simp only [pat,mem_diff,mem_setOf_eq,Finset.forall_mem_insert]
      tauto

/-- On disjoint normalized rectangles, the empty and occupied indicators
have the probabilities of independent Poisson counts being zero and
positive, respectively. -/
theorem regression_marked_occupancy {Ω D ι : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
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
    (b : ι → MarkedBand D) (disjoint : Pairwise fun i j => Disjoint ((b i).region A.shape) ((b j).region A.shape)) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let empty := fun n j => chunkVoid (fun i => Z i ⁻¹' (b j).region (cut n)) 0 n
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ J : Finset ι, MeyerConditions P (fun n i => Z i ⁻¹' (⋃ j ∈ J, (b j).region (cut n))))) →
    ∀ s t : Finset ι, Disjoint s t →
    Tendsto (fun n => P.real {w | (∀ j ∈ s, w ∈ empty n j) ∧ (∀ j ∈ t, w ∉ empty n j)}) atTop
      (𝓝 (Real.exp (-(∑ j ∈ s, (b j).mass μ K)) * ∏ j ∈ t, (1-Real.exp (-(b j).mass μ K)))) := by
  intro cut empty sampling
  apply occupancy_pattern_of_exponents
  · intro n j
    exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (marg (0+i)).measurable (((b j).rows cut).meas n)).compl
  · intro J
    have v := regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 J b
      (fun _ _ _ _ h => disjoint h)
      (sampling.imp_right fun h => ⟨h.1,h.2 J⟩)
    apply v.congr
    intro n
    apply congrArg P.real
    ext w
    simp only [empty,chunkVoid,mem_compl_iff,mem_iUnion,mem_preimage,mem_setOf_eq,not_exists]
    aesop

end
end ExtremalQR.PointProcess
