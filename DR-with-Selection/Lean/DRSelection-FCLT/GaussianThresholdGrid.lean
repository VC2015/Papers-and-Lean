import ThresholdOscillation
import GaussianMaximal

/-! Conditional oscillations of the empirically centered Gaussian multiplier
process indexed by a bounded marked threshold. The full sampling probability
controls the empirical bin masses, and the multiplier probability controls the
within-cell oscillations after the observed outcomes have been held fixed. -/
open MeasureTheory ProbabilityTheory Set Filter Finset
open DRSelection.Inference.GridConsistency DRSelection.Inference
open scoped Topology
noncomputable section
namespace DRSelection.ThresholdLimit

theorem gaussian_grid_bound {V T : Type*} [MeasurableSpace V] {n m : ℕ}
    (Q : Measure V) [IsProbabilityMeasure Q] (w : Fin n → V → ℝ)
    (hw : ∀ i, Measurable (w i)) (hi : iIndepFun w Q) (hN : ∀ i, Q.map (w i) = gaussianReal 0 1)
    (Y b : Fin n → ℝ) {B δ : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |b i| ≤ B) (hδ : 0 < δ)
    (l u : Fin m → ℝ) (y a : T → ℝ)
    (cover : ∀ t, y t = a t ∨ ∃ j, a t = l j ∧ y t ∈ Ico (l j) (u j)) :
    Q.real {ω | ∃ t, δ < |centered Y b w (y t) ω - centered Y b w (a t) ω|} ≤
      (1024 * B^4 / δ^4) * ∑ j, (binMass Y (l j) (u j))^2 :=
  grid_bound Q w (fun π c _ ht => gaussian_prefix_maximal Q (fun i => w (π i))
    (fun i => hw (π i)) (hi.precomp π.injective) (fun i => hN (π i)) c ht)
    Y b hB hb hδ l u y a cover

variable {O S T : Type*} [MeasurableSpace O] [MeasurableSpace S]

noncomputable def sampleY (W : ℕ → O → S) (Y : S → ℝ) (n : ℕ) (d : O) : Fin n → ℝ := fun i => Y (W i d)

theorem bin_mass_slln (μ : Measure O) (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (Y : S → ℝ) (hY : Measurable Y) (l u : ℝ) :
    ∀ᵐ d ∂μ, Tendsto (fun n => binMass (sampleY W Y n d) l u) atTop (𝓝 (P.real (Y ⁻¹' Ioo l u))) := by
  let A := Y ⁻¹' Ioo l u
  have mh : MeasurableSet A := hY measurableSet_Ioo
  have v := DRSelection.FCLT.BracketULLN.endpoint_slln μ P W ind same law
    (A.indicator (fun _ => (1:ℝ))) (measurable_const.indicator mh) ((integrable_const _).indicator mh)
  rw [integral_indicator_const 1 mh,smul_eq_mul,mul_one] at v
  filter_upwards [v] with d hd
  convert hd using 1
  funext n
  unfold binMass sampleY DRSelection.FCLT.BracketULLN.average
  rw [avg_eq]
  have he (i : ℕ) : (if l < Y (W i d) ∧ Y (W i d) < u then (1:ℝ) else 0) =
      A.indicator (fun _ => (1:ℝ)) (W i d) := by
    by_cases h : l < Y (W i d) ∧ Y (W i d) < u
    · exact (if_pos h).trans (indicator_of_mem (show W i d ∈ A from h) (fun _ => (1:ℝ))).symm
    · exact (if_neg h).trans (indicator_of_not_mem (show W i d ∉ A from h) (fun _ => (1:ℝ))).symm
  simp only [he,Fin.sum_univ_eq_sum_range (fun i => A.indicator (fun _ => (1:ℝ)) (W i d))]

theorem gaussian_conditional_grid_oscillation (μ : Measure O) [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P]
    (W : ℕ → O → S) (mw : ∀ i, Measurable (W i))
    (ind : Pairwise fun i j => IndepFun (W i) (W j) μ)
    (same : ∀ i, IdentDistrib (W i) (W 0) μ μ) (law : IdentDistrib (W 0) id μ P)
    (Y : S → ℝ) (hY : Measurable Y) {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (Q : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (Q n)] (w : ∀ n, Fin n → V n → ℝ)
    (hw : ∀ n i, Measurable (w n i)) (hi : ∀ n, iIndepFun (w n) (Q n))
    (hN : ∀ n i, (Q n).map (w n i) = gaussianReal 0 1)
    (b : (n : ℕ) → O → Fin n → ℝ) {B δ κ : ℝ} (hB : 0 ≤ B) (hb : ∀ n d i, |b n d i| ≤ B)
    (hδ : 0 < δ) {m : ℕ} (l u : Fin m → ℝ) (y a : T → ℝ)
    (cover : ∀ t, y t = a t ∨ ∃ j, a t = l j ∧ y t ∈ Ico (l j) (u j))
    (fine : (1024 * B^4 / δ^4) * ∑ j, (P.real (Y ⁻¹' Ioo (l j) (u j)))^2 < κ) :
    Tendsto (fun n => μ.real {d | κ < (Q n).real {v | ∃ t,
      δ < |centered (sampleY W Y n d) (b n d) (w n) (y t) v -
        centered (sampleY W Y n d) (b n d) (w n) (a t) v|}}) atTop (𝓝 0) := by
  let C := 1024 * B^4 / δ^4
  let L := C * ∑ j, (P.real (Y ⁻¹' Ioo (l j) (u j)))^2
  let F (n : ℕ) (d : O) := C * ∑ j, (binMass (sampleY W Y n d) (l j) (u j))^2
  have hl : ∀ᵐ d ∂μ, ∀ j, Tendsto (fun n => binMass (sampleY W Y n d) (l j) (u j)) atTop
      (𝓝 (P.real (Y ⁻¹' Ioo (l j) (u j)))) :=
    ae_all_iff.2 (fun j => bin_mass_slln μ P W ind same law Y hY (l j) (u j))
  have lf : ∀ᵐ d ∂μ, Tendsto (fun n => F n d) atTop (𝓝 L) := by
    filter_upwards [hl] with d hd
    exact tendsto_const_nhds.mul (tendsto_finset_sum _ (fun j _ => (hd j).pow 2))
  have mf (n : ℕ) : Measurable (F n) := by
    have ms (j : Fin m) (i : Fin n) : Measurable (fun d =>
        if l j < Y (W i.val d) ∧ Y (W i.val d) < u j then (1:ℝ) else 0) :=
      measurable_const.ite ((hY.comp (mw i.val)) measurableSet_Ioo) measurable_const
    unfold F binMass sampleY
    simp only [avg_eq]
    fun_prop (disch := solve_by_elim)
  have lim := tendstoInMeasure_of_tendsto_ae (fun n => (mf n).aestronglyMeasurable) lf
  have hp : 0 < κ-L := sub_pos.mpr fine
  have ht := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (lim (κ-L) hp)
  apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa only [ENNReal.toReal_zero] using ht)
  intro n
  apply measureReal_mono (μ := μ)
  intro d hd
  change κ-L ≤ dist (F n d) L
  have hbnd := gaussian_grid_bound (Q n) (w n) (hw n) (hi n) (hN n) (sampleY W Y n d) (b n d)
    hB (hb n d) hδ l u y a cover
  have hfk : κ < F n d := lt_of_lt_of_le hd hbnd
  rw [Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ F n d-L)]
  linarith

end DRSelection.ThresholdLimit
