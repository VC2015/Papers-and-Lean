import GaussianCurve
import CorrelationMonotone
import GaussianMarginal

/-! The pointwise representation for any two measurable threshold events. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace DRSelection.Gaussian

private theorem strict_on_closed {f : ℝ → ℝ} (hc : Continuous f)
    (h : StrictMonoOn f (Ioo (-1:ℝ) 1)) : StrictMonoOn f (Icc (-1:ℝ) 1) := by
  have extendLeft {x t : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) (hxt : x < t) :
      f x ≤ f t := by
    rcases eq_or_lt_of_le hx.1 with he|hi
    · subst x
      apply le_of_tendsto (hc.continuousAt.continuousWithinAt (s := Ioi (-1:ℝ)))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)] with z hz hz'
      exact (h ⟨hz,hz'.trans ht.2⟩ ht hz').le
    · exact (h ⟨hi,hxt.trans ht.2⟩ ht hxt).le
  have extendRight {x t : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) (htx : t < x) :
      f t ≤ f x := by
    rcases eq_or_lt_of_le hx.2 with he|hi
    · subst x
      apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Iio (1:ℝ)))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)] with z hz hz'
      exact (h ht ⟨ht.1.trans hz',hz⟩ hz').le
    · exact (h ht ⟨ht.1.trans htx,hi⟩ htx).le
  intro x hx y hy hxy
  obtain ⟨s,hxs,hsy⟩ := exists_between hxy
  obtain ⟨t,hst,hty⟩ := exists_between hsy
  have hs : s ∈ Ioo (-1:ℝ) 1 := ⟨hx.1.trans_lt hxs,hsy.trans_le hy.2⟩
  have ht : t ∈ Ioo (-1:ℝ) 1 := ⟨hx.1.trans_lt (hxs.trans hst),hty.trans_le hy.2⟩
  exact (extendLeft hx hs hxs).trans_lt ((h hs ht hst).trans_le (extendRight hy ht hty))

theorem curve_strictMonoOn (m c : ℝ) : StrictMonoOn (curve m c) (Icc (-1:ℝ) 1) := by
  apply strict_on_closed (curve_continuous m c)
  intro r hr R hR hlt
  rw [curve_eq_phi2 _ _ _ (abs_lt.mpr hr),curve_eq_phi2 _ _ _ (abs_lt.mpr hR)]
  exact phi2_strictMonoOn_of_marginal m c (gaussianProbitMarginal m) hr hR hlt

theorem existsUnique_correlation (m c w : ℝ)
    (hlo : max 0 (Phi m + Phi c - 1) ≤ w) (hhi : w ≤ min (Phi m) (Phi c)) :
    ∃! r : ℝ, r ∈ Icc (-1:ℝ) 1 ∧ curve m c r = w := by
  have hw : w ∈ Icc (curve m c (-1)) (curve m c 1) := by
    rw [curve_one,curve_neg_one]
    exact ⟨hlo,hhi⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1)
    (curve_continuous m c).continuousOn hw
  exact ⟨r,⟨hr,he⟩,fun s hs => (curve_strictMonoOn m c).injOn hs.1 hr (hs.2.trans he.symm)⟩

/-- The extended local Gaussian CDF on probability coordinates, using the actual
Gaussian score for interior margins. At degenerate margins its value is forced. -/
def score (u : ℝ) : ℝ :=
  if hu : u ∈ Ioo (0:ℝ) 1 then Classical.choose (normal_score_exists hu).exists else 0

theorem phi_score {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : Phi (score u) = u := by
  simp only [score,dif_pos hu]
  exact Classical.choose_spec (normal_score_exists hu).exists

def localGaussian (u v r : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 ∧ v ∈ Ioo (0:ℝ) 1 then curve (score u) (score v) r else min u v

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem intersection_bounds (A B : Set Ω) (hB : MeasurableSet B) :
    P.real (A ∩ B) ∈ Icc (max 0 (P.real A + P.real B - 1)) (min (P.real A) (P.real B)) := by
  have hu : P.real (A ∪ B) ≤ 1 := by simpa [measureReal_def] using
    (measureReal_mono (μ := P) (subset_univ (A ∪ B)))
  have h := measureReal_union_add_inter (μ := P) (s := A) hB
  exact ⟨max_le measureReal_nonneg (by linarith),
    le_min (measureReal_mono inter_subset_left) (measureReal_mono inter_subset_right)⟩

/-- For thresholds with nontrivial marginal event probabilities, the
correlation is uniquely identified, including possible correlations ±1. -/
theorem event_representation_unique (A B : Set Ω) (hB : MeasurableSet B)
    (hAint : P.real A ∈ Ioo (0:ℝ) 1) (hBint : P.real B ∈ Ioo (0:ℝ) 1) :
    ∃! r : ℝ, r ∈ Icc (-1:ℝ) 1 ∧
      localGaussian (P.real A) (P.real B) r = P.real (A ∩ B) := by
  have h := intersection_bounds P A B hB
  simp only [localGaussian, hAint, hBint, and_self, if_true]
  apply existsUnique_correlation
  · simpa [phi_score hAint,phi_score hBint] using h.1
  · simpa [phi_score hAint,phi_score hBint] using h.2

/-- At a degenerate margin every correlation gives the observed joint
probability. This proves precisely the failure of point identification. -/
theorem event_representation_boundary (A B : Set Ω) (hB : MeasurableSet B)
    (boundary : ¬ (P.real A ∈ Ioo (0:ℝ) 1 ∧ P.real B ∈ Ioo (0:ℝ) 1)) (r : ℝ) :
    localGaussian (P.real A) (P.real B) r = P.real (A ∩ B) := by
  have ub (S : Set Ω) : P.real S ≤ 1 := by
    simpa [measureReal_def] using measureReal_mono (μ := P) (subset_univ S)
  have ha : 0 ≤ P.real A := measureReal_nonneg
  have hb : 0 ≤ P.real B := measureReal_nonneg
  have h := intersection_bounds P A B hB
  have hlo := (le_max_right _ _).trans h.1
  have h0 := (le_max_left _ _).trans h.1
  rw [localGaussian, if_neg boundary]
  apply le_antisymm _ h.2
  by_cases hA : 0 < P.real A
  · by_cases a : P.real A < 1
    · by_cases hB0 : 0 < P.real B
      · have hB1 : P.real B = 1 := by
          apply le_antisymm (ub B)
          exact le_of_not_gt fun b => boundary ⟨⟨hA,a⟩,⟨hB0,b⟩⟩
        rw [min_eq_left (hB1 ▸ ub A)]
        linarith
      · rw [min_eq_right (by linarith)]
        linarith
    · rw [min_eq_right (by have := ub B; linarith)]
      linarith
  · rw [min_eq_left (by linarith)]
    linarith

theorem event_representation (A B : Set Ω) (hB : MeasurableSet B) :
    ∃ r ∈ Icc (-1:ℝ) 1, localGaussian (P.real A) (P.real B) r = P.real (A ∩ B) := by
  by_cases hi : P.real A ∈ Ioo (0:ℝ) 1 ∧ P.real B ∈ Ioo (0:ℝ) 1
  · obtain ⟨r, hr, h⟩ := (event_representation_unique P A B hB hi.1 hi.2).exists
    exact ⟨r,hr,h⟩
  · exact ⟨0, ⟨by norm_num,by norm_num⟩, event_representation_boundary P A B hB hi 0⟩

/-- Lemma 2.1 for arbitrary measurable real random variables and thresholds.
The first conclusion covers all marginal probabilities. The second describes
exactly when the representing correlation in the closed interval is unique. -/
theorem localGaussianRepresentation (Y D : Ω → ℝ) (hD : Measurable D) (y d : ℝ) :
    let A := Y ⁻¹' Iic y
    let B := D ⁻¹' Iic d
    (∃ r ∈ Icc (-1:ℝ) 1, localGaussian (P.real A) (P.real B) r = P.real (A ∩ B)) ∧
    ((∃! r : ℝ, r ∈ Icc (-1:ℝ) 1 ∧ localGaussian (P.real A) (P.real B) r = P.real (A ∩ B)) ↔
      P.real A ∈ Ioo (0:ℝ) 1 ∧ P.real B ∈ Ioo (0:ℝ) 1) := by
  dsimp only
  let A := Y ⁻¹' Iic y
  let B := D ⁻¹' Iic d
  have hB : MeasurableSet B := hD measurableSet_Iic
  refine ⟨event_representation P A B hB, ?_, fun h => event_representation_unique P A B hB h.1 h.2⟩
  intro h
  by_contra hg
  have h0 := event_representation_boundary P A B hB hg 0
  have h1 := event_representation_boundary P A B hB hg 1
  have hbad : (0:ℝ) = 1 := h.unique ⟨⟨by norm_num,by norm_num⟩,h0⟩
      ⟨⟨by norm_num,by norm_num⟩,h1⟩
  norm_num at hbad

end DRSelection.Gaussian
