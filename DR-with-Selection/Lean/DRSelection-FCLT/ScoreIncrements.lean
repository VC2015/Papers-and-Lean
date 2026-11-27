import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Threshold increments of a score coordinate

A score takes one value on each of three observable cells: selected below
the threshold, selected above it, and unselected. For a second-step
coordinate the three coefficients are respectively `(q-p)*G`, `q*G`,
and zero. A first-step coordinate has the same value in the two selected
cells. The observation law is the composition-product of a covariate law
with the conditional law of the selection indicator and outcome. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
noncomputable section
namespace DRSelection.ScoreIncrements

variable {Z W Θ : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Cell-score evaluation on an observation. -/
noncomputable def score (D : Set W) (Y : W → ℝ) (a : Fin 3 → Θ → Z → ℝ)
    (y : ℝ) (ξ : Θ) (x : Z × W) : ℝ := by
  classical
  exact if x.2 ∈ D then (if Y x.2 ≤ y then a 0 ξ x.1 else a 1 ξ x.1) else a 2 ξ x.1

/-- The paper's second-step score has these three values, with the
normalized kernel derivative and covariate coordinate absorbed into G. -/
noncomputable def secondCells (p q G : Θ → Z → ℝ) (i : Fin 3) (ξ : Θ) (z : Z) : ℝ :=
  if i = 0 then (q ξ z - p ξ z) * G ξ z else if i = 1 then q ξ z * G ξ z else 0

omit [MeasurableSpace Z] [MeasurableSpace W] in
theorem second_score_formula (D : Set W) (Y : W → ℝ) (p q G : Θ → Z → ℝ)
    (y : ℝ) (ξ : Θ) (x : Z × W) :
    score D Y (secondCells p q G) y ξ x =
      D.indicator (fun w => (q ξ x.1 - p ξ x.1 * (if Y w ≤ y then 1 else 0)) * G ξ x.1) x.2 := by
  classical
  by_cases hd : x.2 ∈ D <;> by_cases hy : Y x.2 ≤ y <;> simp [score,secondCells,hd,hy]

/-- The first-step coefficient is identical in the two selected cells;
changing the outcome threshold leaves the first score fixed. -/
noncomputable def firstCells (p G : Θ → Z → ℝ) (i : Fin 3) (ξ : Θ) (z : Z) : ℝ :=
  if i = 2 then (0-p ξ z)*G ξ z else (1-p ξ z)*G ξ z

omit [MeasurableSpace Z] [MeasurableSpace W] in
theorem first_score_formula (D : Set W) (Y : W → ℝ) (p G : Θ → Z → ℝ)
    (y : ℝ) (ξ : Θ) (x : Z × W) :
    score D Y (firstCells p G) y ξ x =
      (D.indicator (fun _ => (1:ℝ)) x.2 - p ξ x.1) * G ξ x.1 := by
  classical
  by_cases hd : x.2 ∈ D <;> by_cases hy : Y x.2 ≤ y <;> simp [score,firstCells,hd,hy]

/-- The selected cell changes only on this half-open outcome interval. -/
noncomputable def band (D : Set W) (Y : W → ℝ) (y t : ℝ) : Set W :=
  D ∩ Y ⁻¹' Ioc (min y t) (max y t)

theorem measurable_score {D : Set W} (hD : MeasurableSet D) {Y : W → ℝ}
    (hY : Measurable Y) {a : Fin 3 → Θ → Z → ℝ} (ha : ∀ i ξ, Measurable (a i ξ))
    (y : ℝ) (ξ : Θ) : Measurable (score D Y a y ξ) := by
  classical
  exact Measurable.ite (hD.preimage measurable_snd)
    (Measurable.ite (measurableSet_le (hY.comp measurable_snd) measurable_const)
      ((ha 0 ξ).comp measurable_fst) ((ha 1 ξ).comp measurable_fst))
    ((ha 2 ξ).comp measurable_fst)

omit [MeasurableSpace Z] [MeasurableSpace W] in
private theorem parameter_jump {D : Set W} {Y : W → ℝ} {a : Fin 3 → Θ → Z → ℝ}
    {y : ℝ} {ξ η : Θ} {x : Z × W} {L : ℝ}
    (lip : ∀ i, |a i ξ x.1 - a i η x.1| ≤ L) :
    (score D Y a y ξ x - score D Y a y η x)^2 ≤ L^2 := by
  classical
  have each i := sq_le_sq' (abs_le.mp (lip i)).1 (abs_le.mp (lip i)).2
  by_cases hd : x.2 ∈ D
  · by_cases h : Y x.2 ≤ y
    · simpa [score,hd,h] using each 0
    · simpa [score,hd,h] using each 1
  · simpa [score,hd] using each 2

omit [MeasurableSpace Z] [MeasurableSpace W] in
private theorem threshold_jump {D : Set W} {Y : W → ℝ} {a : Fin 3 → Θ → Z → ℝ}
    (y t : ℝ) (η : Θ) (x : Z × W) {B : ℝ} (hb : |a 0 η x.1 - a 1 η x.1| ≤ B) :
    (score D Y a y η x - score D Y a t η x)^2 ≤
      (band D Y y t).indicator (fun _ => B^2) x.2 := by
  classical
  have abc := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
  by_cases hd : x.2 ∈ D
  · by_cases hy : Y x.2 ≤ y
    · by_cases ht : Y x.2 ≤ t
      · simp [score,hd,hy,ht,band,Set.indicator_apply,not_lt.mpr (le_min hy ht)]
      · have hm : x.2 ∈ band D Y y t :=
          ⟨hd,(min_le_right _ _).trans_lt (lt_of_not_ge ht),hy.trans (le_max_left _ _)⟩
        simpa [score,hd,hy,ht,hm] using abc
    · by_cases ht : Y x.2 ≤ t
      · have hm : x.2 ∈ band D Y y t :=
          ⟨hd,(min_le_left _ _).trans_lt (lt_of_not_ge hy),ht.trans (le_max_right _ _)⟩
        rw [Set.indicator_of_mem hm]
        simp only [score,if_pos hd,if_neg hy,if_pos ht]
        nlinarith only [abc]
      · have hm : x.2 ∉ band D Y y t :=
          fun h => (not_le_of_gt (max_lt (lt_of_not_ge hy) (lt_of_not_ge ht))) h.2.2
        simp [score,hd,hy,ht,hm]
  · have hm : x.2 ∉ band D Y y t := fun h => hd h.1
    simp [score,hd,hm]

omit [MeasurableSpace Z] [MeasurableSpace W] in
private theorem squared_jump [PseudoMetricSpace Θ] {D : Set W} {Y : W → ℝ}
    {a : Fin 3 → Θ → Z → ℝ} (y t : ℝ) (ξ η : Θ) (x : Z × W) (B : ℝ)
    (lip : ∀ i, |a i ξ x.1 - a i η x.1| ≤ B * dist ξ η)
    (jump : |a 0 η x.1 - a 1 η x.1| ≤ B) :
    (score D Y a y ξ x - score D Y a t η x)^2 ≤
      2 * (dist ξ η^2 * B^2 + (band D Y y t).indicator (fun _ => B^2) x.2) := by
  have p := parameter_jump (D := D) (Y := Y) (a := a) (y := y) (x := x) lip
  have q := threshold_jump (D := D) (Y := Y) (a := a) y t η x jump
  nlinarith only [p, q, sq_nonneg (score D Y a y ξ x - 2 * score D Y a y η x + score D Y a t η x)]

/-- Bounded density of the selected subdistribution gives an interval-mass
bound at any two thresholds in the region where the density is bounded. -/
theorem band_mass_of_density (ν : Measure W) (D : Set W) (Y : W → ℝ)
    (y t M : ℝ) (f : ℝ → ℝ)
    (mass : ν.real (band D Y y t) = ∫ v in Ioc (min y t) (max y t), f v)
    (hf : IntegrableOn f (Ioc (min y t) (max y t)))
    (hd : ∀ v ∈ Ioc (min y t) (max y t), f v ≤ M) :
    ν.real (band D Y y t) ≤ M * |y-t| := by
  rw [mass]
  calc
    _ ≤ ∫ _ in Ioc (min y t) (max y t), M :=
      integral_mono_ae hf (integrableOn_const.2 (Or.inr (by simp [Real.volume_Ioc])))
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hd))
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ((min_le_left _ _).trans (le_max_left _ _)),
        smul_eq_mul, mul_comm]
      rcases le_total y t with h | h
      · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]

/-- When the paper specifies the density given selection, its contribution
to the conditional selected subdistribution carries a propensity factor.
This factor is at most one, so the same density bound applies to the band. -/
theorem band_mass_of_selected_density (ν : Measure W) (D : Set W) (Y : W → ℝ)
    (y t M p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ)
    (mass : ν.real (band D Y y t) = p * ∫ v in Ioc (min y t) (max y t), f v)
    (hf : IntegrableOn f (Ioc (min y t) (max y t)))
    (hd : ∀ v ∈ Ioc (min y t) (max y t), 0 ≤ f v ∧ f v ≤ M) :
    ν.real (band D Y y t) ≤ M * |y-t| := by
  apply band_mass_of_density ν D Y y t M (fun v => p*f v) _ (hf.const_mul p)
  · intro v hv
    obtain ⟨lo,hi⟩ := hd v hv
    exact (mul_le_of_le_one_left lo hp.2).trans hi
  · rwa [integral_const_mul]

/-- Derivative envelopes for a smooth cell coefficient on a convex parameter
neighborhood give the coordinatewise Lipschitz inequality used below. -/
theorem coefficient_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {f : E → ℝ} {C : ℝ}
    (diff : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (bounded : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C) {x x' : E} (hx : x ∈ K) (hx' : x' ∈ K) :
    |f x - f x'| ≤ C * dist x x' := by
  simpa only [Real.norm_eq_abs, dist_eq_norm] using
    hK.norm_image_sub_le_of_norm_fderiv_le diff bounded hx' hx

/-- Compact covariate support and a compact convex coefficient neighborhood
give a common constant for all three cell Lipschitz coefficients and the
threshold jump whenever the coefficients and their parameter derivatives
are continuous there. -/
theorem compact_envelope {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace V] {K : Set E} {S : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    (hS : IsCompact S) (a : Fin 3 → E → V → ℝ)
    (ha : ContinuousOn (fun w : Fin 3 × E × V => |a w.1 w.2.1 w.2.2|)
      (univ ×ˢ (K ×ˢ S)))
    (hder : ContinuousOn (fun w : Fin 3 × E × V => ‖fderiv ℝ (fun x => a w.1 x w.2.2) w.2.1‖)
      (univ ×ˢ (K ×ˢ S)))
    (diff : ∀ i, ∀ z ∈ S, ∀ x ∈ K, DifferentiableAt ℝ (fun t => a i t z) x) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ i, ∀ z ∈ S, ∀ x ∈ K, ∀ x' ∈ K, |a i x z - a i x' z| ≤ C * dist x x') ∧
      (∀ z ∈ S, ∀ x ∈ K, |a 0 x z - a 1 x z| ≤ C) := by
  have compact : IsCompact ((univ : Set (Fin 3)) ×ˢ (K ×ˢ S)) :=
    isCompact_univ.prod (hK.prod hS)
  obtain ⟨L,hL⟩ := compact.bddAbove_image hder
  obtain ⟨A,hA⟩ := compact.bddAbove_image ha
  let C := max 0 (max L (2*A))
  have hLC : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hAC : 2*A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_,?_⟩
  · intro i z hz x hx x' hx'
    apply coefficient_lipschitz hc (diff i z hz) _ hx hx'
    exact fun t ht => (hL ⟨(i,t,z),⟨mem_univ _,ht,hz⟩,rfl⟩).trans hLC
  · intro z hz x hx
    have h₀ : |a 0 x z| ≤ A := hA ⟨(0,x,z),⟨mem_univ _,hx,hz⟩,rfl⟩
    have h₁ : |a 1 x z| ≤ A := hA ⟨(1,x,z),⟨mem_univ _,hx,hz⟩,rfl⟩
    linarith only [abs_sub (a 0 x z) (a 1 x z),h₀,h₁,hAC]

/-- The increment bound for one score coordinate under the joint observation
law. The envelope controls both the change of a coefficient on the parameter
neighborhood and the jump between the two selected cells. -/
theorem score_increment [PseudoMetricSpace Θ]
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel Z W) [IsMarkovKernel κ]
    {D : Set W} (hD : MeasurableSet D) {Y : W → ℝ} (hY : Measurable Y)
    {a : Fin 3 → Θ → Z → ℝ} (ha : ∀ i ξ, Measurable (a i ξ))
    (y t : ℝ) (ξ η : Θ) (B : Z → ℝ) (hB : Integrable (fun z => B z^2) μ)
    (lip : ∀ i z, |a i ξ z - a i η z| ≤ B z * dist ξ η)
    (jump : ∀ z, |a 0 η z - a 1 η z| ≤ B z)
    {M : ℝ} (band_prob : ∀ᵐ z ∂μ, (κ z).real (band D Y y t) ≤ M * |y-t|) :
    let Δ := fun x => score D Y a y ξ x - score D Y a t η x
    Integrable (fun x => Δ x^2) (μ ⊗ₘ κ) ∧
      (∫ x, Δ x^2 ∂(μ ⊗ₘ κ)) ≤
        2 * (dist ξ η ^ 2 + M * |y-t|) * ∫ z, B z^2 ∂μ := by
  classical
  let A := band D Y y t
  let E := fun x : Z × W => B x.1 ^ 2
  let I := (Prod.snd ⁻¹' A).indicator E
  let Δ := fun x => score D Y a y ξ x - score D Y a t η x
  have hA : MeasurableSet A := hD.inter (hY measurableSet_Ioc)
  have hE : Integrable E (μ ⊗ₘ κ) := by
    have aux : Integrable (fun z => B z^2) (Measure.map Prod.fst (μ ⊗ₘ κ)) := by
      change Integrable _ (μ ⊗ₘ κ).fst
      rwa [Measure.fst_compProd]
    exact aux.comp_measurable measurable_fst
  have hI : Integrable I (μ ⊗ₘ κ) := hE.indicator (hA.preimage measurable_snd)
  have integrable_upper : Integrable (fun x => 2 * (dist ξ η^2 * E x + I x)) (μ ⊗ₘ κ) :=
    ((hE.const_mul _).add hI).const_mul _
  have bound (x : Z × W) : Δ x^2 ≤ 2 * (dist ξ η^2 * E x + I x) := by
    have hI' : I x = A.indicator (fun _ => B x.1^2) x.2 := by
      by_cases h : x.2 ∈ A <;> simp [I,E,Set.indicator_apply,h]
    rw [hI']
    exact squared_jump (D := D) (Y := Y) y t ξ η x (B x.1) (fun i => lip i x.1) (jump x.1)
  have hΔ : Integrable (fun x => Δ x^2) (μ ⊗ₘ κ) :=
    integrable_upper.mono' (((measurable_score hD hY ha y ξ).sub
      (measurable_score hD hY ha t η)).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact bound x)
  refine ⟨hΔ,?_⟩
  have avgE : (∫ x, E x ∂(μ ⊗ₘ κ)) = ∫ z, B z^2 ∂μ := by
    rw [Measure.integral_compProd hE]
    simp [E]
  have avgI : (∫ x, I x ∂(μ ⊗ₘ κ)) ≤ (M*|y-t|) * ∫ z, B z^2 ∂μ := by
    rw [Measure.integral_compProd hI, ←integral_const_mul]
    have inner (z : Z) : (∫ w, I (z,w) ∂κ z) = (κ z).real A * B z^2 := by
      change (∫ w, A.indicator (fun _ => B z^2) w ∂κ z) = _
      rw [integral_indicator_const _ hA,smul_eq_mul]
    simp_rw [inner]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      mul_nonneg measureReal_nonneg (sq_nonneg _)) (hB.const_mul _) ?_
    filter_upwards [band_prob] with z hz
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  calc
    _ ≤ ∫ x, 2 * (dist ξ η^2 * E x + I x) ∂(μ ⊗ₘ κ) :=
      integral_mono hΔ integrable_upper bound
    _ = 2 * (dist ξ η^2 * (∫ x, E x ∂(μ ⊗ₘ κ)) + ∫ x, I x ∂(μ ⊗ₘ κ)) := by
      rw [integral_const_mul,integral_add (hE.const_mul _) hI,integral_const_mul]
    _ ≤ _ := by rw [avgE]; linarith only [avgI]


/-- With a constant coefficient envelope, the unconditional probability of
the selected wage band suffices. The covariate and outcome may have any
joint law satisfying that band bound. -/
theorem score_increment_constant [PseudoMetricSpace Θ]
    (ν : Measure (Z × W)) [IsProbabilityMeasure ν]
    {D : Set W} (hD : MeasurableSet D) {Y : W → ℝ} (hY : Measurable Y)
    {a : Fin 3 → Θ → Z → ℝ} (ha : ∀ i ξ, Measurable (a i ξ))
    (y t : ℝ) (ξ η : Θ) (C : ℝ)
    (lip : ∀ i z, |a i ξ z - a i η z| ≤ C * dist ξ η)
    (jump : ∀ z, |a 0 η z - a 1 η z| ≤ C)
    {M : ℝ} (band_prob : ν.real (Prod.snd ⁻¹' band D Y y t) ≤ M * |y-t|) :
    let Δ := fun x => score D Y a y ξ x - score D Y a t η x
    Integrable (fun x => Δ x^2) ν ∧
      (∫ x, Δ x^2 ∂ν) ≤ 2 * (dist ξ η ^ 2 + M * |y-t|) * C^2 := by
  classical
  let A : Set (Z × W) := Prod.snd ⁻¹' band D Y y t
  let I := A.indicator (fun _ => C^2)
  let Δ := fun x => score D Y a y ξ x - score D Y a t η x
  have hA : MeasurableSet A := (hD.inter (hY measurableSet_Ioc)).preimage measurable_snd
  have hI : Integrable I ν := (integrable_const _).indicator hA
  have hu : Integrable (fun x => 2 * (dist ξ η^2 * C^2 + I x)) ν :=
    ((integrable_const _).add hI).const_mul _
  have bound (x) : Δ x^2 ≤ 2 * (dist ξ η^2 * C^2 + I x) :=
    squared_jump (D := D) (Y := Y) y t ξ η x C (fun i => lip i x.1) (jump x.1)
  have hΔ : Integrable (fun x => Δ x^2) ν :=
    hu.mono' (((measurable_score hD hY ha y ξ).sub
      (measurable_score hD hY ha t η)).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact bound x)
  refine ⟨hΔ,?_⟩
  calc
    _ ≤ ∫ x, 2 * (dist ξ η^2 * C^2 + I x) ∂ν := integral_mono hΔ hu bound
    _ = 2 * (dist ξ η^2 * C^2 + ν.real A * C^2) := by
      rw [integral_const_mul,integral_add (integrable_const _) hI]
      simp [I,integral_indicator_const _ hA,smul_eq_mul]
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_right band_prob (sq_nonneg C)
      change ν.real A * C^2 ≤ _ at hb
      linarith only [hb]

/-- For the centered Gaussian limit of an empirical process, the squared
canonical distance is the variance of the corresponding score difference.
The same rate holds after centering. -/
theorem score_canonical_distance [PseudoMetricSpace Θ]
    (μ : Measure Z) [IsProbabilityMeasure μ] (κ : Kernel Z W) [IsMarkovKernel κ]
    {D : Set W} (hD : MeasurableSet D) {Y : W → ℝ} (hY : Measurable Y)
    {a : Fin 3 → Θ → Z → ℝ} (ha : ∀ i ξ, Measurable (a i ξ))
    (y t : ℝ) (ξ η : Θ) (B : Z → ℝ) (hB : Integrable (fun z => B z^2) μ)
    (lip : ∀ i z, |a i ξ z - a i η z| ≤ B z * dist ξ η)
    (jump : ∀ z, |a 0 η z - a 1 η z| ≤ B z)
    {M : ℝ} (band_prob : ∀ᵐ z ∂μ, (κ z).real (band D Y y t) ≤ M * |y-t|) :
    variance (fun x => score D Y a y ξ x - score D Y a t η x) (μ ⊗ₘ κ) ≤
      2 * (dist ξ η ^ 2 + M * |y-t|) * ∫ z, B z^2 ∂μ := by
  have h := score_increment μ κ hD hY ha y t ξ η B hB lip jump band_prob
  exact (variance_le_expectation_sq (((measurable_score hD hY ha y ξ).sub
    (measurable_score hD hY ha t η)).aestronglyMeasurable)).trans h.2

end DRSelection.ScoreIncrements

