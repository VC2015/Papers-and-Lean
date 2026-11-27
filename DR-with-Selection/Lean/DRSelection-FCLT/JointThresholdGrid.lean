import GaussianThresholdGrid
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Max

/-! A within-bin crossing at an arbitrary real threshold is already a
crossing at one observed outcome. This finite representation supplies a
measurable product-space envelope, even when the requested threshold
index set is uncountable. -/

open MeasureTheory Set Filter Finset ProbabilityTheory
open DRSelection.Inference.GridConsistency DRSelection.Inference
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

private theorem centered_congr {V : Type*} {n : ℕ} {Y b : Fin n → ℝ}
    (w : Fin n → V → ℝ) {x y : ℝ} (h : ∀ i, Y i ≤ x ↔ Y i ≤ y) (v : V) :
    centered Y b w x v = centered Y b w y v := by
  have eq : cut Y b x = cut Y b y := by funext i; simp [cut,h i]
  simp [centered,raw,eq]

theorem crossing_at_observation {V : Type*} {n : ℕ} (Y b : Fin n → ℝ) (w : Fin n → V → ℝ)
    (v : V) {l u δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ y ∈ Ico l u, δ < |centered Y b w y v - centered Y b w l v|) ↔
      ∃ i, Y i ∈ Ico l u ∧ δ < |centered Y b w (Y i) v - centered Y b w l v| := by
  constructor
  · rintro ⟨y,hy,h⟩
    let s := univ.filter (fun i => l < Y i ∧ Y i ≤ y)
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmax⟩ := s.exists_max_image Y hs
      have hh : l < Y i ∧ Y i ≤ y := (mem_filter.mp hi).2
      refine ⟨i,⟨hh.1.le,hh.2.trans_lt hy.2⟩,?_⟩
      have same (j : Fin n) : Y j ≤ y ↔ Y j ≤ Y i := by
        refine ⟨fun h' => ?_,fun h' => h'.trans hh.2⟩
        by_cases hlow : l < Y j
        · exact hmax _ (mem_filter.mpr ⟨mem_univ _,hlow,h'⟩)
        · exact (le_of_not_gt hlow).trans hh.1.le
      rwa [← centered_congr w same]
    · have same (j : Fin n) : Y j ≤ y ↔ Y j ≤ l := by
        refine ⟨fun h' => le_of_not_gt (fun hl => hs ⟨j,mem_filter.mpr ⟨mem_univ _,hl,h'⟩⟩),fun h' => h'.trans hy.1⟩
      rw [centered_congr w same,sub_self,abs_zero] at h
      exact (not_lt_of_ge hδ h).elim
  · rintro ⟨i,hi,h⟩
    exact ⟨_,hi,h⟩

private theorem prod_real_integral {D V : Type*} [MeasurableSpace D] [MeasurableSpace V]
    (P : Measure D) [IsProbabilityMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (A : Set (D × V)) (hA : MeasurableSet A) :
    (P.prod Q).real A = ∫ d, Q.real (Prod.mk d ⁻¹' A) ∂P := by
  rw [← integral_indicator_one hA]
  change (∫ p : D × V, A.indicator (fun _ => (1:ℝ)) p ∂P.prod Q) = _
  rw [integral_prod _ ((integrable_const (1:ℝ)).indicator hA)]
  apply integral_congr_ae
  filter_upwards with d
  change (∫ v, (Prod.mk d ⁻¹' A).indicator (1:V → ℝ) v ∂Q) = _
  exact integral_indicator_one (measurable_prodMk_left hA)

private theorem measurable_centered {D V : Type*} [MeasurableSpace D] [MeasurableSpace V]
    {n : ℕ} {Y b : D → Fin n → ℝ} {w : Fin n → V → ℝ} {t : D → ℝ}
    (mY : ∀ i, Measurable (fun d => Y d i)) (mb : ∀ i, Measurable (fun d => b d i))
    (mw : ∀ i, Measurable (w i)) (mt : Measurable t) :
    Measurable (fun p : D × V => centered (Y p.1) (b p.1) w (t p.1) p.2) := by
  have mc (i : Fin n) : Measurable (fun p : D × V => cut (Y p.1) (b p.1) (t p.1) i) :=
    ((mb i).comp measurable_fst).ite (measurableSet_le ((mY i).comp measurable_fst) (mt.comp measurable_fst))
      measurable_const
  unfold centered raw weightedPrefix
  simp only [avg_eq,Fin.isLt,if_true]
  fun_prop (disch := solve_by_elim)

/-- An unconditional sampling-and-multiplier outer probability bound for all
thresholds at once. Its right side uses the actual expected empirical squared
bin masses. -/
theorem joint_grid_bound {D V T : Type*} [MeasurableSpace D] [MeasurableSpace V] {n m : ℕ}
    (P : Measure D) [IsProbabilityMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (Y b : D → Fin n → ℝ) (mY : ∀ i, Measurable (fun d => Y d i))
    (mb : ∀ i, Measurable (fun d => b d i)) (w : Fin n → V → ℝ) (mw : ∀ i, Measurable (w i))
    (hi : iIndepFun w Q) (hN : ∀ i, Q.map (w i) = gaussianReal 0 1)
    {B δ : ℝ} (hB : 0 ≤ B) (hb : ∀ d i, |b d i| ≤ B) (hδ : 0 < δ)
    (l u : Fin m → ℝ) (y a : T → ℝ)
    (cover : ∀ t, y t = a t ∨ ∃ j, a t = l j ∧ y t ∈ Ico (l j) (u j)) :
    (P.prod Q).real {p | ∃ t, δ < |centered (Y p.1) (b p.1) w (y t) p.2 -
      centered (Y p.1) (b p.1) w (a t) p.2|} ≤
    ∫ d, (1024 * B^4 / δ^4) * ∑ j, (binMass (Y d) (l j) (u j))^2 ∂P := by
  let C := 1024 * B^4 / δ^4
  let A := {p : D × V | ∃ (j : Fin m) (i : Fin n), Y p.1 i ∈ Ico (l j) (u j) ∧
    δ < |centered (Y p.1) (b p.1) w (Y p.1 i) p.2 - centered (Y p.1) (b p.1) w (l j) p.2|}
  have ha : MeasurableSet A := by
    simp only [A,setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro i
    exact (((mY i).comp measurable_fst) measurableSet_Ico).inter
      (measurableSet_lt measurable_const (((measurable_centered mY mb mw (mY i)).sub
        (measurable_centered mY mb mw (measurable_const (a := l j)))).abs))
  have sub : {p : D × V | ∃ t, δ < |centered (Y p.1) (b p.1) w (y t) p.2 -
      centered (Y p.1) (b p.1) w (a t) p.2|} ⊆ A := by
    rintro p ⟨t,ht⟩
    obtain he|⟨j,hj,hy⟩ := cover t
    · simp [he] at ht
      linarith
    · refine ⟨j,(crossing_at_observation (Y p.1) (b p.1) w p.2 hδ.le).mp ⟨_,hy,hj ▸ ht⟩⟩
  have bd (d : D) : Q.real (Prod.mk d ⁻¹' A) ≤ C * ∑ j, (binMass (Y d) (l j) (u j))^2 := by
    let x (i : Fin m × Fin n) := if Y d i.2 ∈ Ico (l i.1) (u i.1) then Y d i.2 else l i.1
    let a' (i : Fin m × Fin n) := l i.1
    have cov' (i : Fin m × Fin n) : x i = a' i ∨ ∃ j, a' i = l j ∧ x i ∈ Ico (l j) (u j) := by
      by_cases h : Y d i.2 ∈ Ico (l i.1) (u i.1)
      · exact Or.inr ⟨i.1,rfl,by simpa only [x,if_pos h] using h⟩
      · exact Or.inl (if_neg h)
    refine (measureReal_mono (μ := Q) ?_).trans (gaussian_grid_bound Q w mw hi hN (Y d) (b d) hB
      (hb d) hδ l u x a' cov')
    rintro v ⟨j,i,hij,he⟩
    exact ⟨(j,i),by simpa only [x,a',if_pos hij] using he⟩
  have mf (j : Fin m) : Measurable (fun d => binMass (Y d) (l j) (u j)) := by
    have mc (i : Fin n) : Measurable (fun d => if l j < Y d i ∧ Y d i < u j then (1:ℝ) else 0) :=
      measurable_const.ite ((mY i) measurableSet_Ioo) measurable_const
    simp only [binMass,avg_eq]; fun_prop (disch := solve_by_elim)
  have mF : Measurable (fun d => C * ∑ j, (binMass (Y d) (l j) (u j))^2) := by fun_prop
  have iF : Integrable (fun d => C * ∑ j, (binMass (Y d) (l j) (u j))^2) P := by
    apply (integrable_const (C * m)).mono' mF.aestronglyMeasurable
    filter_upwards with d
    have hC : 0 ≤ C := by dsimp [C]; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hC (sum_nonneg fun _ _ => sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hC
    calc
      _ ≤ ∑ _ : Fin m, (1:ℝ)^2 := sum_le_sum fun j _ =>
        pow_le_pow_left₀ (binMass_nonneg _ _ _) (binMass_le_one _ _ _) 2
      _ = _ := by simp
  exact (measureReal_mono sub).trans ((prod_real_integral P Q A ha).le.trans
    (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) iF (.of_forall bd)))

/-- For a fixed threshold grid, the expectation of the empirical fourth-moment
bound converges to its population counterpart. -/
theorem empirical_mass_bound_limit {O S : Type*} [MeasurableSpace O] [MeasurableSpace S]
    (μ : Measure O) [IsProbabilityMeasure μ] (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i))
    (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (Y : S → ℝ) (hY : Measurable Y) {m : ℕ} (l u : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun n => ∫ d, C * ∑ j, (binMass (sampleY W Y n d) (l j) (u j))^2 ∂μ) atTop
      (𝓝 (C * ∑ j, (P.real (Y ⁻¹' Ioo (l j) (u j)))^2)) := by
  let L := C * ∑ j, (P.real (Y ⁻¹' Ioo (l j) (u j)))^2
  have he : (∫ _ : O, L ∂μ) = L := by simp
  change Tendsto _ _ (𝓝 L)
  rw [← he]
  apply tendsto_integral_of_dominated_convergence (fun _ : O => C * m)
  · intro n
    have mf (j : Fin m) : Measurable (fun d => binMass (sampleY W Y n d) (l j) (u j)) := by
      have mc (i : Fin n) : Measurable (fun d => if l j < Y (W i.val d) ∧ Y (W i.val d) < u j
          then (1:ℝ) else 0) := measurable_const.ite ((hY.comp (mw i.val)) measurableSet_Ioo) measurable_const
      simp only [binMass,avg_eq,sampleY]; fun_prop (disch := solve_by_elim)
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards with d
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hC (sum_nonneg fun _ _ => sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hC
    calc
      _ ≤ ∑ _ : Fin m, (1:ℝ)^2 := sum_le_sum fun j _ =>
        pow_le_pow_left₀ (binMass_nonneg _ _ _) (binMass_le_one _ _ _) 2
      _ = _ := by simp
  · have hs := ae_all_iff.2 (fun j : Fin m => bin_mass_slln μ P W ind same law Y hY (l j) (u j))
    filter_upwards [hs] with d hd
    exact tendsto_const_nhds.mul (tendsto_finset_sum _ (fun j _ => (hd j).pow 2))

end DRSelection.ThresholdLimit
