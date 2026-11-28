import ExtremalQR.RegressionUpperIntegrals
import ExtremalQR.RegressionArrivalTests
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology Classical BoundedContinuousFunction
namespace ExtremalQR.Extreme
open PointProcess Classification Inversion TailQuantiles
noncomputable section

/-- The upper face of a common window for finitely many cut hinges exists
in every tail domain, with strict interior predictors in the Fréchet case. -/
theorem hinge_chart_upper {D : Type*} [TopologicalSpace D] [CompactSpace D] {d : ℕ}
    (v : Fin d → D → ℝ) (cv : ∀ i, Continuous (v i)) (δ : ℝ) (h : ℝ → ℝ)
    (domain : h = id ∨ (∃ ξ < (0:ℝ), h = fun s => Real.exp (-ξ*s)) ∨
      (∃ ξ > (0:ℝ), h = (fun s => -Real.exp (-ξ*s)) ∧ 0 < δ ∧ ∀ i x, v i x < 0)) :
    ∃ u, -δ ≤ h u ∧ ∀ i x, v i x ≤ h u := by
  let S := insert (-δ) (⋃ i, range (v i))
  have cS : IsCompact S := (isCompact_iUnion (fun i => isCompact_range (cv i))).insert _
  obtain ⟨m,hm,top⟩ := cS.exists_isGreatest ⟨-δ,mem_insert _ _⟩
  have reaches : ∃ u, m ≤ h u := by
    rcases domain with rfl | ⟨ξ,hξ,rfl⟩ | ⟨ξ,hξ,rfl,hδ,interior⟩
    · exact ⟨m,le_rfl⟩
    · let y := max m 1
      have hy : 0 < y := zero_lt_one.trans_le (le_max_right _ _)
      refine ⟨Real.log y / (-ξ),?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hξ.ne),Real.exp_log hy]
      exact le_max_left _ _
    · have neg : m < 0 := by
        rcases (mem_insert_iff.mp hm) with rfl | h
        · linarith
        · obtain ⟨i,x,rfl⟩ := mem_iUnion.mp h
          exact interior i x
      refine ⟨Real.log (-m) / (-ξ),?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hξ.ne'),Real.exp_log (neg_pos.mpr neg),neg_neg]
  obtain ⟨u,hu⟩ := reaches
  exact ⟨u,(top (mem_insert _ _)).trans hu,fun i x => (top (mem_insert_of_mem _
    (mem_iUnion.mpr ⟨i,mem_range_self x⟩))).trans hu⟩

/-- The vector in (9.35) uses the actual normalized responses and a single
marked arrival sequence for all coefficients. -/
theorem normalized_joint_hinge_integrals_of_void {Ω Ω' D : Type*} {d : ℕ} [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    ∀ (δ u : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) → -δ ≤ A.shape u →
      (∀ i x, v i x ≤ A.shape u) →
    (∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, (a i).hi ≤ u) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), Tendsto (fun n => P.real (chunkVoid
          (fun i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))) 0 n)) atTop
          (𝓝 (Real.exp (-(∑ j ∈ S, (a j).mass μ K))))) →
    let g := fun z : ℝ × D => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => cutHinge δ z.1 (v i z.2))
    ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i) g (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro cut norm δ u v cv hd upper sampling g f
  have cg : Continuous g := (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i =>
    (cutHinge_continuous δ).comp (continuous_fst.prodMk ((cv i).comp continuous_snd)))
  have off (z : ℝ × D) (hz : A.shape u < z.1) : g z = 0 := by
    ext i
    exact cutHinge_right δ _ _ ((upper i z.2).trans hz.le) (hd.trans hz.le)
  exact regression_upper_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1
    mK pK R Y mY indY law u g cg off sampling f

theorem normalized_joint_hinge_integrals {Ω Ω' D : Type*} {d : ℕ} [PseudoMetricSpace D] [CompactSpace D] [SecondCountableTopology D] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace D] [BorelSpace D]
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
    (mK : Measurable K) (pK : ∀ x, 0 < K x)
    (R : Measure Ω') [IsProbabilityMeasure R] (Y : ℕ → Ω' → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (indY : iIndepFun Y R) (law : ∀ i, R.map (Y i) = (expMeasure 1).prod μ) :
    let cut := fun n v => A.center (q n)+A.scale (q n)*A.shape v
    let norm := fun n (z : ℝ × D) => ((z.1-A.center (q n))/A.scale (q n),z.2)
    ∀ (δ u : ℝ) (v : Fin d → D → ℝ), (∀ i, Continuous (v i)) → -δ ≤ A.shape u →
      (∀ i x, v i x ≤ A.shape u) →
    (iIndepFun Z P ∨ ((∀ k, P.map (fun w i => Z (k+i) w) = P.map (fun w i => Z i w)) ∧
      ∀ (m : ℕ) (a : Fin m → MarkedBand D), (∀ i, (a i).hi ≤ u) →
        (Pairwise fun i j => Disjoint ((a i).region A.shape) ((a j).region A.shape)) →
        ∀ S : Finset (Fin m), MeyerConditions P
          (fun n i => Z i ⁻¹' (⋃ j ∈ S, (a j).region (cut n))))) →
    let g := fun z : ℝ × D => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => cutHinge δ z.1 (v i z.2))
    ∀ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ, Tendsto (fun n => ∫ w, f (windowSum (fun i => norm n ∘ Z i) g (w,n)) ∂P) atTop
      (𝓝 (∫ w, f (∑' i, g
        (A.shape (Real.log (markedArrivalTime (fun j => Y j w) (i+1)/K (Y i w).2)),(Y i w).2)) ∂ R)) := by
  intro cut norm δ u v cv hd upper sampling
  apply normalized_joint_hinge_integrals_of_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 mK pK R Y mY indY law δ u v cv hd upper 
  intro m a ok dis S
  exact regression_union_void P ν Z marg μ G mG conditional A r q hq K H bounded r1 S a
    (fun _ _ _ _ ne => dis ne) (sampling.imp_right fun hs => ⟨hs.1,hs.2 m a ok dis S⟩)

end
end ExtremalQR.Extreme
