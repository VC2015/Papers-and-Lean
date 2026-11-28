import ExtremalQR.CutoffCriterion
import ExtremalQR.StoppedArrivals

/-! For Fréchet arrivals the canonical criterion equals infinity
simultaneously at every coefficient outside the closed design domain.
A countable design basis makes the probability-one event independent
of the coefficient. -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology
namespace ExtremalQR.Extreme
open PointProcess
noncomputable section

theorem frechet_arrival_exterior {Ω D : Type*} [MeasurableSpace Ω] [TopologicalSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [OpensMeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure D) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] (Y : ℕ → Ω → ℝ × D) (mY : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y P) (law : ∀ i, P.map (Y i) = (expMeasure 1).prod μ) :
    ∀ᵐ w ∂P, ∀ (v : D → ℝ), Continuous v → (∃ x, 0 < v x) →
      ∀ (J : ℕ → ℝ), (∀ i, J i ≤ 0) → ∀ (d : ℝ),
      (⨆ s : Finset ℕ, ((d + ∑ i ∈ s, hinge (J i) (v (Y i w).2) : ℝ) : EReal)) = ⊤ := by
  classical
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasureExponential (by norm_num)
  let mark := fun i w => (Y i w).2
  have lawM (i) : P.map (mark i) = μ := by
    change P.map (Prod.snd ∘ Y i) = _
    rw [← Measure.map_map measurable_snd (mY i),law,Measure.map_snd_prod,measure_univ,one_smul]
  let basis := countableBasis D
  letI : Countable basis := (countable_countableBasis D).to_subtype
  have openB (B : basis) : IsOpen (B : Set D) := (isBasis_countableBasis D).isOpen B.2
  have visits := Tightness.ae_region_visits mark (fun B : basis => (B : Set D)) (fun i => (mY i).snd)
    (fun B => (openB B).measurableSet) (ind.comp (fun _ => Prod.snd) (fun _ => measurable_snd))
    (fun B => μ (B : Set D)) (fun B => ((openB B).measure_pos μ (nonempty_of_mem_countableBasis B.2)).ne')
    (fun B i => by rw [← Measure.map_apply (mY i).snd (openB B).measurableSet]; rw [lawM])
  filter_upwards [visits] with w hw
  intro v cv ⟨x,hx⟩ J hJ d
  let ε := v x/2
  have he : 0 < ε := half_pos hx
  obtain ⟨B,hB,_,sub⟩ := (isBasis_countableBasis D).exists_subset_of_mem_open
    (show x ∈ {z | ε < v z} by change v x/2 < v x; linarith) (isOpen_lt continuous_const cv)
  apply eq_top_iff.mpr
  by_contra! fail
  obtain ⟨b,ub,_⟩ := EReal.exists_between_coe_real fail
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-d)/ε)
  obtain ⟨s,hs,card⟩ := (hw ⟨B,hB⟩).exists_subset_card_eq N
  have low : (s.card : ℝ)*ε ≤ ∑ i ∈ s, hinge (J i) (v (Y i w).2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hv : ε < v (Y i w).2 := sub (hs hi)
    exact (show ε ≤ v (Y i w).2 - J i by linarith [hJ i]).trans (le_max_left _ _)
  have high := EReal.coe_lt_coe_iff.mp ((le_iSup (fun s : Finset ℕ =>
    ((d+∑ i ∈ s, hinge (J i) (v (Y i w).2) : ℝ) : EReal)) s).trans_lt ub)
  rw [card] at low
  linarith [(div_lt_iff₀ he).mp hN]
end
end ExtremalQR.Extreme
