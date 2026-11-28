import ExtremalQR.GeneralScoreCLT
import ExtremalQR.Inversion
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Quantile-score moments from the conditional response law

At a fixed design value the quantile hits are nested. Their marginal probabilities and
pairwise intersections therefore determine the first two moments of every finite projection.
Integrating these conditional moments against the design distribution retains the dependence
of each fitted quantile on the covariates.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory BigOperators Topology

namespace ExtremalQR.KernelScores
open ExtremalQR.Intermediate

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- One centered hit is weighted by a design-dependent scalar. -/
noncomputable def weightedHit (b q : X → ℝ) (a : ℝ) (z : X × ℝ) : ℝ :=
  b z.1 * (eventHit (Iio (q z.1)) z.2 - a)

/-- A finite projection of the sample score for the actual pair of design and response. -/
noncomputable def kernelProjectedScore (b q : ι → X → ℝ) (a : ι → ℝ) (z : X × ℝ) : ℝ :=
  ∑ i, weightedHit (b i) (q i) (a i) z

theorem measurable_weightedHit {b q : X → ℝ} (hb : Measurable b) (hq : Measurable q) (a : ℝ) :
    Measurable (weightedHit b q a) := by
  let A : Set (X × ℝ) := {z | z.2 < q z.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd (hq.comp measurable_fst)
  exact (hb.comp measurable_fst).mul (((measurable_const.indicator hA).sub
    (measurable_const (a := a))))

theorem measurable_kernelProjectedScore {b q : ι → X → ℝ} (hb : ∀ i, Measurable (b i))
    (hq : ∀ i, Measurable (q i)) (a : ι → ℝ) : Measurable (kernelProjectedScore b q a) :=
  Finset.measurable_sum _ fun i _ => measurable_weightedHit (hb i) (hq i) _

omit [MeasurableSpace X] in
private theorem abs_weightedHit {b q : X → ℝ} {B : ℝ} (hb : ∀ x, |b x| ≤ B) (a : ℝ) (z : X × ℝ) :
    |weightedHit b q a z| ≤ B * (1 + |a|) := by
  rw [weightedHit, abs_mul]
  have hh : |eventHit (Iio (q z.1)) z.2| ≤ 1 := by
    by_cases hy : z.2 < q z.1 <;> simp [eventHit, hy]
  exact mul_le_mul (hb z.1) ((abs_sub _ _).trans (add_le_add_right hh _))
    (abs_nonneg _) ((abs_nonneg _).trans (hb z.1))

omit [MeasurableSpace X] in
/-- Bounded design weights bound the projection uniformly over observations. -/
theorem kernelProjectedScore_bound (b q : ι → X → ℝ) (a B : ι → ℝ)
    (hB : ∀ i x, |b i x| ≤ B i) (z : X × ℝ) :
    |kernelProjectedScore b q a z| ≤ ∑ i, B i * (1 + |a i|) :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_weightedHit (hB i) (a i) z)

private theorem integrable_bounded {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]
    {f : S → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ s, |f s| ≤ B) : Integrable f ν :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun s => by
    simpa only [Real.norm_eq_abs] using hb s)

/-- Exact conditional quantile calibration gives a zero unconditional score. -/
theorem kernelProjectedScore_mean (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b q : ι → X → ℝ) (a B : ι → ℝ)
    (hb : ∀ i, Measurable (b i)) (hq : ∀ i, Measurable (q i)) (hB : ∀ i x, |b i x| ≤ B i)
    (hcal : ∀ i, ∀ᵐ x ∂μ, (κ x).real (Iio (q i x)) = a i) :
    (∫ z, kernelProjectedScore b q a z ∂(μ ⊗ₘ κ)) = 0 := by
  have hi i : Integrable (weightedHit (b i) (q i) (a i)) (μ ⊗ₘ κ) :=
    integrable_bounded _ (measurable_weightedHit (hb i) (hq i) _) (abs_weightedHit (hB i) _)
  rw [show (∫ z, kernelProjectedScore b q a z ∂(μ ⊗ₘ κ)) =
      ∑ i, ∫ z, weightedHit (b i) (q i) (a i) z ∂(μ ⊗ₘ κ) from
    integral_finset_sum _ (fun i _ => hi i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.integral_compProd (hi i)]
  apply integral_eq_zero_of_ae
  filter_upwards [hcal i] with x hx
  simp only [weightedHit, integral_const_mul, eventHit]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator_const _ measurableSet_Iio]
  simp [hx, measureReal_def] at *

/-- The cross-level covariance is the probability of the smaller hit minus the product of its
two marginal probabilities. The covariate weights are integrated under the actual design law. -/
theorem kernelProjectedScore_second (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b q : ι → X → ℝ) (l B : ι → ℝ) (p : ℝ)
    (hb : ∀ i, Measurable (b i)) (hq : ∀ i, Measurable (q i)) (hB : ∀ i x, |b i x| ≤ B i)
    (hord : ∀ i j, l i ≤ l j → ∀ᵐ x ∂μ, q i x ≤ q j x)
    (hcal : ∀ i, ∀ᵐ x ∂μ, (κ x).real (Iio (q i x)) = p * l i) :
    (∫ z, (kernelProjectedScore b q (fun i => p * l i) z)^2 ∂(μ ⊗ₘ κ)) =
      p * (∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * min (l i) (l j)) -
      p^2 * (∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * (l i * l j)) := by
  let w i := weightedHit (b i) (q i) (p*l i)
  have hi i j : Integrable (fun z => w i z * w j z) (μ ⊗ₘ κ) := by
    apply integrable_bounded _ ((measurable_weightedHit (hb i) (hq i) _).mul
      (measurable_weightedHit (hb j) (hq j) _))
    intro z
    rw [abs_mul]
    exact mul_le_mul (abs_weightedHit (hB i) _ z) (abs_weightedHit (hB j) _ z)
      (abs_nonneg _) ((abs_nonneg _).trans (abs_weightedHit (q := q i) (hB i) (p*l i) z))
  have ht (i j : ι) : ∫ z, w i z * w j z ∂(μ ⊗ₘ κ) =
      (∫ x, b i x * b j x ∂μ) * (p * min (l i) (l j) - (p*l i)*(p*l j)) := by
    rw [Measure.integral_compProd (hi i j), ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hcal i, hcal j, ae_all_iff.mpr (hord i j), ae_all_iff.mpr (hord j i)]
      with x hci hcj hoij hoji
    let c (a : ι) (y : ℝ) := eventHit (Iio (q a x)) y - p*l a
    have hterm (y : ℝ) : w i (x,y) * w j (x,y) = (b i x * b j x) * (c i y * c j y) := by
      dsimp [w, c, weightedHit]; ring
    simp_rw [hterm]
    rw [integral_const_mul]
    congr 1
    rcases le_total (l i) (l j) with hij | hji
    · simpa [c, hci, hcj, min_eq_left hij] using
        nested_score_covariance (κ x) measurableSet_Iio measurableSet_Iio (Iio_subset_Iio (hoij hij))
    · simpa [c, hci, hcj, min_eq_right hji, mul_comm] using
        nested_score_covariance (κ x) measurableSet_Iio measurableSet_Iio (Iio_subset_Iio (hoji hji))
  have hs (z) : (kernelProjectedScore b q (fun i => p*l i) z)^2 =
      ∑ i, ∑ j, w i z * w j z := by
    rw [kernelProjectedScore, pow_two, Finset.sum_mul_sum]
  simp_rw [hs]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j)]
  simp only [ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Dividing by the marginal quantile order leaves the Brownian covariance kernel
`min(l i,l j)` in the limit. -/
theorem kernelProjectedScore_sq_ratio (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b : ι → X → ℝ) (q : ℕ → ι → X → ℝ)
    (l B : ι → ℝ) (p : ℕ → ℝ) (hb : ∀ i, Measurable (b i))
    (hq : ∀ n i, Measurable (q n i)) (hB : ∀ i x, |b i x| ≤ B i)
    (hord : ∀ n i j, l i ≤ l j → ∀ᵐ x ∂μ, q n i x ≤ q n j x)
    (hcal : ∀ n i, ∀ᵐ x ∂μ, (κ x).real (Iio (q n i x)) = p n * l i)
    (hsmall : Tendsto p atTop (𝓝 0)) (hp : ∀ n, 0 < p n) :
    Tendsto (fun n => (∫ z, (kernelProjectedScore b (q n) (fun i => p n*l i) z)^2 ∂(μ ⊗ₘ κ)) / p n)
      atTop (𝓝 (∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * min (l i) (l j))) := by
  let D := ∑ i, ∑ j, (∫ x, b i x*b j x ∂μ) * min (l i) (l j)
  let C := ∑ i, ∑ j, (∫ x, b i x*b j x ∂μ) * (l i*l j)
  have h : Tendsto (fun n => D - p n * C) atTop (𝓝 D) := by
    simpa using (tendsto_const_nhds (x := D)).sub (hsmall.mul_const C)
  apply h.congr
  intro n
  rw [kernelProjectedScore_second μ κ b (q n) l B (p n) hb (hq n) hB (hord n) (hcal n)]
  change D - p n * C = (p n * D - (p n)^2 * C) / p n
  field_simp [(hp n).ne']
  ring

/-- For i.i.d. observations with the stated conditional response law, each finite
projection of the intermediate quantile scores has a Gaussian characteristic-function
limit. Its variance includes cross-products of the design weights at distinct levels. -/
theorem iid_kernel_score_charFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b : ι → X → ℝ) (q : ℕ → ι → X → ℝ)
    (l : ι → ℝ) (B : ι → NNReal) (T : ℕ → ℕ) (p : ℕ → ℝ)
    (Y : (n : ℕ) → Fin (T n) → Ω → X × ℝ)
    (hmY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (hlaw : ∀ n i, P.map (Y n i) = μ ⊗ₘ κ) (hb : ∀ i, Measurable (b i))
    (hq : ∀ n i, Measurable (q n i)) (hB : ∀ i x, |b i x| ≤ B i)
    (hord : ∀ n i j, l i ≤ l j → ∀ᵐ x ∂μ, q n i x ≤ q n j x)
    (hcal : ∀ n i, ∀ᵐ x ∂μ, (κ x).real (Iio (q n i x)) = p n * l i)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n * (T n : ℝ)) atTop atTop) (t : ℝ) :
    let D := ∑ i, ∑ j, (∫ x, b i x * b j x ∂μ) * min (l i) (l j)
    Tendsto (fun n => charFun (P.map (fun ω =>
      (∑ j, kernelProjectedScore b (q n) (fun i => p n*l i) (Y n j ω)) /
        Real.sqrt (p n * (T n : ℝ)))) t) atTop (𝓝 (charFun (gaussianReal 0 D.toNNReal) t)) := by
  intro D
  let f n := kernelProjectedScore b (q n) (fun i => p n*l i)
  let v n := ∫ z, (f n z)^2 ∂(μ ⊗ₘ κ)
  have hv := kernelProjectedScore_sq_ratio μ κ b q l (fun i => (B i : ℝ)) p hb hq hB hord hcal hsmall hp
  have hD : 0 ≤ D := le_of_tendsto_of_tendsto' tendsto_const_nhds hv (fun n =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hp n).le)
  apply IntermediateScore.iid_projection_charFun_tendsto P (μ ⊗ₘ κ) T p v f
    (fun n => measurable_kernelProjectedScore hb (hq n) _) Y hmY hind hlaw
    (B := ∑ i, (B i : ℝ)*2) (Finset.sum_nonneg fun i _ => by positivity) _ _
    (fun _ => rfl) hT hp hcount _ t
  · intro n
    apply ae_of_all
    intro z
    apply (kernelProjectedScore_bound b (q n) _ (fun i => B i) hB z).trans
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨x, hx⟩ := (hcal n i).exists
    have h0 : 0 ≤ p n*l i := hx ▸ measureReal_nonneg
    have h1 : p n*l i ≤ 1 := hx ▸ measureReal_le_one
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (by linarith) (B i).coe_nonneg
  · exact fun n => kernelProjectedScore_mean μ κ b (q n) _ _ hb (hq n) hB (hcal n)
  · simpa only [Real.coe_toNNReal _ hD] using hv

/-- The finite vector of intermediate quantile scores converges weakly under the actual
conditional response law. The limiting Gaussian is specified by its characteristic function,
which permits a singular covariance matrix. Repeated levels allow several covariate
coordinates at the same quantile. -/
theorem iid_kernel_score_joint_weak {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b : Fin k → X → ℝ) (q : ℕ → Fin k → X → ℝ)
    (l : Fin k → ℝ) (B : Fin k → NNReal) (T : ℕ → ℕ) (p : ℕ → ℝ)
    (Y : (n : ℕ) → Fin (T n) → Ω → X × ℝ)
    (hmY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (hlaw : ∀ n i, P.map (Y n i) = μ ⊗ₘ κ) (hb : ∀ i, Measurable (b i))
    (hq : ∀ n i, Measurable (q n i)) (hB : ∀ i x, |b i x| ≤ B i)
    (hord : ∀ n i j, l i ≤ l j → ∀ᵐ x ∂μ, q n i x ≤ q n j x)
    (hcal : ∀ n i, ∀ᵐ x ∂μ, (κ x).real (Iio (q n i x)) = p n * l i)
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n * (T n : ℝ)) atTop atTop) :
    let D := fun i j => (∫ x, b i x * b j x ∂μ) * min (l i) (l j)
    ∃ G : ProbabilityMeasure (Fin k → ℝ),
      (∀ t : Fin k → ℝ, (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i*t i):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      Tendsto (fun n => GeneralScoreCLT.rowLaw P (Y n) (hmY n)
        (fun z i => weightedHit (b i) (q n i) (p n*l i) z)
        (fun i => measurable_weightedHit (hb i) (hq n i) _) (p n)) atTop (𝓝 G) := by
  intro D
  apply GeneralScoreCLT.iid_score_joint_weak P (μ ⊗ₘ κ) T p Y hmY hind hlaw
    (fun n z i => weightedHit (b i) (q n i) (p n*l i) z)
    (fun n i => measurable_weightedHit (hb i) (hq n i) _) (fun i => B i * 2) _ D _ _ _ hT hp hcount
  · intro n i
    apply ae_of_all
    intro z
    obtain ⟨x, hx⟩ := (hcal n i).exists
    have h0 : 0 ≤ p n*l i := hx ▸ measureReal_nonneg
    have h1 : p n*l i ≤ 1 := hx ▸ measureReal_le_one
    apply (abs_weightedHit (hB i) (p n*l i) z).trans
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (by linarith) (B i).coe_nonneg
  · intro i j
    dsimp [D]
    rw [min_comm (l i)]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun _ => mul_comm _ _)
  · intro n i
    simpa only [kernelProjectedScore, Fintype.sum_unique] using
      kernelProjectedScore_mean (ι := Unit) μ κ (fun _ => b i) (fun _ => q n i) (fun _ => p n*l i)
        (fun _ => B i) (fun _ => hb i) (fun _ => hq n i) (fun _ => hB i) (fun _ => hcal n i)
  · intro t
    let w (i : Fin k) (x : X) := t i * b i x
    have hbt i x : |w i x| ≤ |t i| *(B i : ℝ) := by
      dsimp [w]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _)
    have h := kernelProjectedScore_sq_ratio μ κ w q l (fun i => |t i| * (B i : ℝ)) p
      (fun i => (hb i).const_mul _) hq hbt hord hcal hsmall hp
    have hcoeff (i j) : (∫ x, w i x * w j x ∂μ) * min (l i) (l j) = (t i*t j)*D i j := by
      have hmul x : w i x * w j x = (t i*t j)*(b i x*b j x) := by dsimp [w]; ring
      simp only [hmul, integral_const_mul, D]
      ring
    simp_rw [hcoeff] at h
    apply h.congr
    intro n
    have heq (z) : kernelProjectedScore w (q n) (fun i => p n*l i) z =
        ∑ j, t j * weightedHit (b j) (q n j) (p n*l j) z := by
      unfold kernelProjectedScore
      apply Finset.sum_congr rfl
      intro j _
      dsimp [weightedHit, w]
      ring
    simp only [heq]

/-- A generalized quantile cut of a locally continuous conditional CDF gives exact
calibration for the strict inequality used by the score. -/
theorem strict_hit_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] {a y : ℝ}
    (hcut : Inversion.QuantileCut (cdf ν) a y) (hc : ContinuousAt (cdf ν) y) :
    ν.real (Iio y) = a := by
  have hl : ∀ᶠ z in 𝓝[<] y, cdf ν z ≤ a :=
    (show ∀ᶠ z in 𝓝[<] y, z < y from self_mem_nhdsWithin).mono fun z hz => hcut.below z hz
  have hr : ∀ᶠ z in 𝓝[>] y, a ≤ cdf ν z :=
    (show ∀ᶠ z in 𝓝[>] y, y < z from self_mem_nhdsWithin).mono fun z hz => (hcut.above z hz).le
  have eq : cdf ν y = a := le_antisymm
    (le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hl)
    (ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hr)
  have left : Function.leftLim (cdf ν) y = cdf ν y :=
    tendsto_nhds_unique ((cdf ν).mono.tendsto_leftLim y)
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
  rw [measureReal_def, ← measure_cdf ν, (cdf ν).measure_Iio (tendsto_cdf_atBot ν) y,
    left, sub_zero, ENNReal.toReal_ofReal (cdf_nonneg ν y), eq]

/-- Ordered probability levels have ordered quantile cuts, even across jumps in the CDF. -/
theorem ordered_cuts {F : ℝ → ℝ} {a b u v : ℝ} (hu : Inversion.QuantileCut F a u)
    (hv : Inversion.QuantileCut F b v) (hab : a ≤ b) : u ≤ v := by
  by_contra! h
  obtain ⟨w, hvw, hwu⟩ := exists_between h
  exact (not_lt_of_ge ((hu.below w hwu).trans hab)) (hv.above w hvw)

/-- With generalized conditional quantiles and continuity of the conditional CDF at each
quantile, calibration and nesting follow and the full joint weak limit holds. -/
theorem iid_conditional_quantile_score_joint_weak {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (b : Fin k → X → ℝ) (q : ℕ → Fin k → X → ℝ)
    (l : Fin k → ℝ) (B : Fin k → NNReal) (T : ℕ → ℕ) (p : ℕ → ℝ)
    (Y : (n : ℕ) → Fin (T n) → Ω → X × ℝ)
    (hmY : ∀ n i, Measurable (Y n i)) (hind : ∀ n, iIndepFun (Y n) P)
    (hlaw : ∀ n i, P.map (Y n i) = μ ⊗ₘ κ) (hb : ∀ i, Measurable (b i))
    (hq : ∀ n i, Measurable (q n i)) (hB : ∀ i x, |b i x| ≤ B i)
    (hcut : ∀ n i, ∀ᵐ x ∂μ, Inversion.QuantileCut (cdf (κ x)) (p n * l i) (q n i x))
    (hcont : ∀ n i, ∀ᵐ x ∂μ, ContinuousAt (cdf (κ x)) (q n i x))
    (hT : ∀ n, 0 < T n) (hp : ∀ n, 0 < p n) (hsmall : Tendsto p atTop (𝓝 0))
    (hcount : Tendsto (fun n => p n * (T n : ℝ)) atTop atTop) :
    let D := fun i j => (∫ x, b i x * b j x ∂μ) * min (l i) (l j)
    ∃ G : ProbabilityMeasure (Fin k → ℝ),
      (∀ t : Fin k → ℝ, (∫ x : Fin k → ℝ, Complex.exp ((↑(∑ i, x i*t i):ℂ)*Complex.I) ∂G) =
        Complex.exp (-(↑(∑ i, ∑ j, (t i*t j)*D i j):ℂ)/2)) ∧
      Tendsto (fun n => GeneralScoreCLT.rowLaw P (Y n) (hmY n)
        (fun z i => weightedHit (b i) (q n i) (p n*l i) z)
        (fun i => measurable_weightedHit (hb i) (hq n i) _) (p n)) atTop (𝓝 G) := by
  apply iid_kernel_score_joint_weak P μ κ b q l B T p Y hmY hind hlaw hb hq hB _ _ hT hp hsmall hcount
  · intro n i j hij
    filter_upwards [hcut n i, hcut n j] with x hci hcj
    exact ordered_cuts hci hcj (mul_le_mul_of_nonneg_left hij (hp n).le)
  · intro n i
    filter_upwards [hcut n i, hcont n i] with x hci hcon
    exact strict_hit_probability (κ x) hci hcon

end ExtremalQR.KernelScores
