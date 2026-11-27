import GaussianRepresentation
import Mathlib.Probability.CDF

/-! Probability-rank thresholds for continuous, mixed and discrete laws.
The event rank ≤ Φ(y) expresses the finite score threshold without assigning a
real-valued score to a possible positive atom at rank 1. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
noncomputable section
namespace DRSelection.RankTransform

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The distribution of the ordinary probability rank `F(X)` has CDF at most
the identity. The bound includes atomic laws. -/
theorem rank_bound {u : ℝ} (hu : 0 ≤ u) :
    μ.real {x | cdf μ x ≤ u} ≤ u := by
  let S := {x | cdf μ x ≤ u}
  have lower : ∀ {x y : ℝ}, x ≤ y → y ∈ S → x ∈ S := fun h hy => (monotone_cdf μ h).trans hy
  change μ.real S ≤ u
  by_cases hm : ∃ x ∈ S, ∀ y ∈ S, y ≤ x
  · obtain ⟨x,hx,hb⟩ := hm
    have e : S = Iic x := Subset.antisymm (fun y hy => hb y hy) (fun _ hy => lower hy hx)
    rw [e, ← cdf_eq_real]
    exact hx
  · let T := {q : ℚ | (q:ℝ) ∈ S}
    have repr : S = ⋃ q ∈ T, Iic (q:ℝ) := by
      ext x
      simp only [mem_iUnion,mem_Iic]
      constructor
      · intro hx
        have ex : ∃ y ∈ S, x < y := by
          by_contra! hh
          exact hm ⟨x,hx,hh⟩
        obtain ⟨y,hy,hxy⟩ := ex
        obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hxy
        exact ⟨q,lower hqy.le hy,hxq.le⟩
      · rintro ⟨q,hq,hxq⟩
        exact lower hxq hq
    have dir : DirectedOn (fun a b : ℚ => Iic (a:ℝ) ⊆ Iic (b:ℝ)) T := by
      intro a ha b hb
      rcases le_total a b with h|h
      · exact ⟨b,hb,Iic_subset_Iic.mpr (by exact_mod_cast h),Subset.rfl⟩
      · exact ⟨a,ha,Subset.rfl,Iic_subset_Iic.mpr (by exact_mod_cast h)⟩
    apply ENNReal.toReal_le_of_le_ofReal hu
    rw [repr, measure_biUnion_eq_iSup (Set.to_countable T) dir]
    exact iSup_le fun q => iSup_le fun hq =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hu).2
        (by simpa only [cdf_eq_real, Measure.real] using (show cdf μ (q:ℝ) ≤ u from hq))

/-- Replacing a rank cutoff by the actual probability of the corresponding
event leaves the event unchanged. This is the gap argument in Appendix A.7. -/
theorem rank_event_idempotent {u : ℝ} (hu : 0 ≤ u) :
    {x | cdf μ x ≤ u} = {x | cdf μ x ≤ μ.real {w | cdf μ w ≤ u}} := by
  ext x
  constructor
  · intro h
    rw [mem_setOf_eq,cdf_eq_real]
    exact measureReal_mono (fun w hw => (monotone_cdf μ hw).trans h)
  · exact fun h => h.trans (rank_bound μ hu)

/-- If the CDF is continuous, every interior rank cutoff is attained and
the upper bound is an equality, i.e. the ordinary rank is uniform. -/
theorem rank_probability {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hc : Continuous (cdf μ : ℝ → ℝ)) : μ.real {x | cdf μ x ≤ u} = u := by
  obtain ⟨l,hl⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
  obtain ⟨r,hr⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  obtain ⟨x,hx⟩ := intermediate_value_univ l r hc (show u ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  apply le_antisymm (rank_bound μ hu.1.le)
  rw [← hx, cdf_eq_real μ x]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro y hy
  simpa only [mem_setOf_eq, ← cdf_eq_real] using (monotone_cdf μ hy)

open DRSelection.Gaussian

theorem measurable_score : Measurable score := by
  apply measurable_of_Iic
  intro t
  have eq : score ⁻¹' Iic t =
      (Ioo 0 1 ∩ Iic (Phi t)) ∪ (if 0 ≤ t then (Ioo (0:ℝ) 1)ᶜ else ∅) := by
    ext u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · have rel : score u ≤ t ↔ u ≤ Phi t := by
        simpa only [phi_score h] using (phi_strictMono.le_iff_le (a := score u) (b := t)).symm
      by_cases ht : 0 ≤ t <;> simp [Set.mem_Iic, h, ht, rel]
    · have z : score u = 0 := by simp [score,h]
      by_cases ht : 0 ≤ t <;> simp [Set.mem_Iic,h,ht,z]
  rw [eq]
  apply MeasurableSet.union (measurableSet_Ioo.inter measurableSet_Iic)
  split_ifs <;> measurability

theorem rank_interior_ae (hc : Continuous (cdf μ : ℝ → ℝ)) :
    ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0:ℝ) 1 := by
  have h0 : μ {x | cdf μ x ≤ 0} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 <|
    le_antisymm (rank_bound μ le_rfl) (measureReal_nonneg)
  let S := {x | 1 ≤ cdf μ x}
  have h1 : μ S = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    apply le_antisymm _ measureReal_nonneg
    by_contra! hpos
    let u := 1 - μ.real S / 2
    have hs : μ.real S ≤ 1 := by simpa using (measureReal_mono (μ := μ) (subset_univ S))
    have hu : u ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
    have hsub : S ⊆ {x | cdf μ x ≤ u}ᶜ := by
      intro x hx hxu
      exact (not_le_of_gt hu.2) (le_trans hx hxu)
    have h := measureReal_mono (μ := μ) hsub
    rw [measureReal_compl (measurableSet_le hc.measurable measurable_const),measureReal_univ_eq_one,
      rank_probability μ hu hc] at h
    dsimp [u] at h
    linarith
  have hm0 : ∀ᵐ x ∂μ, ¬ cdf μ x ≤ 0 := ae_iff.mpr (by simpa using h0)
  have hm1 : ∀ᵐ x ∂μ, ¬ 1 ≤ cdf μ x := ae_iff.mpr (by simpa [S] using h1)
  filter_upwards [hm0,hm1] with x hx h'x using ⟨lt_of_not_ge hx,lt_of_not_ge h'x⟩

/-- For a continuous CDF, the probability-normal score has exactly the
standard normal law. The convention for the inverse at 0 and 1 is immaterial. -/
theorem normal_score_law (hc : Continuous (cdf μ : ℝ → ℝ)) :
    μ.map (fun x => score (cdf μ x)) = gaussianReal 0 1 := by
  let f := fun x => score (cdf μ x)
  have hf : Measurable f := measurable_score.comp hc.measurable
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map hf.aemeasurable
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real,cdf_eq_real, ← phi_eq_gaussian_probability]
  change (μ.map f).real (Iic t) = Phi t
  rw [Measure.real,Measure.map_apply hf measurableSet_Iic]
  have eq : f ⁻¹' Iic t =ᵐ[μ] {x | cdf μ x ≤ Phi t} := by
    filter_upwards [rank_interior_ae μ hc] with x hx
    change (score (cdf μ x) ≤ t) = (cdf μ x ≤ Phi t)
    apply propext
    simpa only [phi_score hx] using (phi_strictMono.le_iff_le (a := score (cdf μ x)) (b := t)).symm
  rw [measure_congr eq]
  apply rank_probability μ _ hc
  exact ⟨(phi_mem_unit (t-1)).1.trans_lt (phi_strictMono (by linarith)),
         (phi_strictMono (show t<t+1 by linarith)).trans_le (phi_mem_unit (t+1)).2⟩

/-- Composing with the underlying random outcome transports this normal law
to its original probability space. -/
theorem normal_score_law_of_variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hc : Continuous (cdf (P.map Y) : ℝ → ℝ)) :
    P.map (fun w => score (cdf (P.map Y) (Y w))) = gaussianReal 0 1 := by
  letI : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map hY.aemeasurable
  exact (Measure.map_map (measurable_score.comp hc.measurable) hY).symm.trans
    (normal_score_law (P.map Y) hc)

end DRSelection.RankTransform
