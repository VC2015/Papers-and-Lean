import ExtremalQR.StationaryBlockCLT
import ExtremalQR.RegressionBlockLindeberg
import ExtremalQR.RegressionScoreCovariance
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace ExtremalQR.PointProcess
open Classification TailQuantiles Inversion KernelScores Curvature
noncomputable section

/-- Gaussian characteristic-function limit for every finite projection of
the actual intermediate regression scores under stationary sampling. -/
theorem stationary_projected_score_clt {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X ℝ) [IsMarkovKernel κ] (Z : ℕ → Ω → X × ℝ)
    (stat : ∀ j, P.map (fun w i => Z (j+i) w) = P.map (fun w i => Z i w))
    (marg : ∀ i, MeasurePreserving (Z i) P (μ ⊗ₘ κ))
    {e : Endpoint} {F : ℝ → ℝ} (A : Domain e F) (ref : Reference e F)
    (Q : ℝ → ℝ) (cuts : ∀ᶠ v in 𝓝[>] (0:ℝ), QuantileCut F v (Q v))
    (K : X → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (rangeK : ∀ x, K x ∈ Icc lo hi)
    (r1 : TendstoUniformly (fun z x => (κ x).real (Iic z)/F z) K e.filter)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (count : Tendsto (fun n : ℕ => (n:ℝ)*τ n) atTop atTop)
    (C M φ : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (rate : 2 < φ)
    (mix : ∀ t s : ℕ, 0 < s → ∀ U, MeasurableSet[observationField Z (Iic t)] U →
       ∀ V, MeasurableSet[observationField Z (Ici (t+s))] V →
       |P.real (U ∩ V)-P.real U*P.real V| ≤ M*(s:ℝ)^(-φ))
    (pair : ∀ᶠ u in e.filter, ∀ i s : ℕ, 0 < s →
       P.real ({w | (Z i w).2 ≤ u} ∩ {w | (Z (i+s) w).2 ≤ u}) ≤ C*((μ ⊗ₘ κ).real {z | z.2 ≤ u})^2)
    (q : X → ℝ → ℝ) {ξ : ℝ} (dens : QuantileDensities Q q K ξ)
    (qc : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ x, QuantileCut (fun v => (κ x).real (Iic v)) u (q x u))
    {d : ℕ} (b : Fin d → X → ℝ) (mb : ∀ i, Measurable (b i)) (B : ℝ) (bp : 0 < B)
    (hb : ∀ i x, |b i x| ≤ B) (l : Fin d → ℝ) (hl : ∀ i, 0 < l i)
    (mq : ∀ n i, Measurable (fun x => q x (l i*τ n))) :
    let f := fun n => kernelProjectedScore b (fun i x => q x (l i*τ n)) (fun i => l i*τ n)
    let D := ∑ i, ∑ j, (∫ x, b i x*b j x ∂μ)*min (l i) (l j)
    Tendsto (fun n : ℕ => ∫ w, Complex.exp ((((∑ i ∈ Finset.range n, f n (Z i w))/Real.sqrt (n*τ n):ℝ):ℂ)*Complex.I) ∂P)
      atTop (𝓝 (Complex.exp (((-D/2:ℝ):ℂ)))) := by
  intro f D
  let G := fun x t => (κ x).real (Iic t)
  have mG (t : ℝ) : Measurable (fun x => G x t) := (κ.measurable_coe measurableSet_Iic).ennreal_toReal
  have conditional (t : ℝ) : (μ ⊗ₘ κ).real {z : X × ℝ | z.2 ≤ t} = ∫ x, G x t ∂μ := by
    let E := {z : X × ℝ | z.2 ≤ t}
    have mE : MeasurableSet E := measurableSet_le measurable_snd measurable_const
    have h := Measure.integral_compProd (μ := μ) (κ := κ) ((integrable_const (1:ℝ)).indicator mE)
    rw [integral_indicator_const _ mE] at h
    simp only [smul_eq_mul,mul_one] at h
    apply h.trans
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (∫ y, (Iic t).indicator (fun _ => (1:ℝ)) y ∂κ x) = _
      simp [G,integral_indicator_const _ measurableSet_Iic]
  obtain ⟨ts,pos⟩ := tendsto_nhdsWithin_iff.mp hτ
  have ltau (v : ℝ) (hv : 0 < v) : Tendsto (fun n => v*τ n) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ts.const_mul v,pos.mono fun n h => mul_pos hv h⟩
  let u := fun n j => weightedHit (b j) (fun x => q x (l j*τ n)) (l j*τ n)
  have mu n j : Measurable (u n j) := measurable_weightedHit (mb _) (mq n j) _
  have mf n : Measurable (f n) := measurable_kernelProjectedScore mb (mq n) _
  have mZ i := (marg i).measurable
  have bounds n j z : |u n j z| ≤ B*(1+|l j*τ n|) := by
    rw [show u n j z = b j z.1*(Intermediate.eventHit (Iio (q z.1 (l j*τ n))) z.2-l j*τ n) from rfl,abs_mul]
    apply mul_le_mul (hb _ _) _ (abs_nonneg _) bp.le
    apply (abs_sub _ _).trans
    apply add_le_add_right
    by_cases h : z.2 < q z.1 (l j*τ n) <;> simp [Intermediate.eventHit,h]
  have lp n i j : MemLp (u n j ∘ Z i) 2 P := MemLp.of_bound ((mu n j).comp (mZ i)).aestronglyMeasurable _
    (.of_forall fun w => bounds n j _)
  have lpf n i : MemLp (f n ∘ Z i) 2 P := by
    change MemLp (fun w => ∑ j, u n j (Z i w)) 2 P
    exact memLp_finset_sum Finset.univ fun j _ => lp n i j
  have push (i) (h : X × ℝ → ℝ) (mh : Measurable h) : (∫ w, h (Z i w) ∂P) = ∫ z, h z ∂(μ ⊗ₘ κ) := by
    rw [← (marg i).map_eq,integral_map (mZ i).aemeasurable mh.aestronglyMeasurable]
  have ac := dens.calibration (fun x => κ x) qc hlo rangeK
  have quant := eventually_all.mpr (fun j => (ltau (l j) (hl j)).eventually (qc.and ac))
  have means : ∀ᶠ n in atTop, ∀ i j, (∫ w, u n j (Z i w) ∂P) = 0 := by
    filter_upwards [quant] with n hn i j
    rw [push i _ (mu n j)]
    simpa [kernelProjectedScore,u] using kernelProjectedScore_mean (ι := Unit) μ κ (fun _ => b j)
      (fun _ x => q x (l j*τ n)) (fun _ => l j*τ n) (fun _ => B) (fun _ => mb j) (fun _ => mq n j)
      (fun _ => hb j) (fun _ => ae_of_all _ fun x => ((hn j).2 x).1)
  let v := fun n s => ∫ w, f n (Z 0 w)*f n (Z s w) ∂P
  refine stationary_block_clt P Z mZ stat f mf τ pos lpf ?_ v (fun _ _ => rfl) D ?_ ?_ M φ hM rate mix ?_
  · filter_upwards [means] with n hn i
    change (∫ w, ∑ j, u n j (Z i w) ∂P) = _
    have ig j : Integrable (fun w => u n j (Z i w)) P := (lp n i j).integrable one_le_two
    simp only [integral_finset_sum _ (fun j _ => ig j),hn,Finset.sum_const_zero]
  · let T := ∑ i, ∑ j, (∫ x, b i x*b j x ∂μ)*(l i*l j)
    have lim : Tendsto (fun n => D-τ n*T) atTop (𝓝 D) := by simpa using (tendsto_const_nhds (x := D)).sub (ts.mul_const T)
    apply lim.congr'
    filter_upwards [quant,pos] with n hn pn
    have vv : v n 0 = ∫ z, (f n z)^2 ∂(μ ⊗ₘ κ) := by
      simpa only [v,pow_two] using push 0 (fun z => f n z*f n z) ((mf n).mul (mf n))
    rw [vv]
    have mom := kernelProjectedScore_second μ κ b (fun j x => q x (l j*τ n)) l (fun _ => B) (τ n) mb
      (mq n) hb (fun i j h => ae_of_all _ fun x => ordered_cuts ((hn i).1 x) ((hn j).1 x)
        (mul_le_mul_of_nonneg_right h pn.le))
      (fun i => ae_of_all _ fun x => by simpa only [mul_comm (τ n)] using ((hn i).2 x).1)
    change D-τ n*T = (∫ z, (kernelProjectedScore b _ (fun j => l j*τ n) z)^2 ∂(μ ⊗ₘ κ))/τ n
    simp_rw [mul_comm (τ n) (l _)] at mom
    rw [mom]
    change D-τ n*T = (τ n*D-(τ n)^2*T)/τ n
    field_simp [ne_of_gt (show 0 < τ n from pn)]; ring
  · let a := fun n s i j => ∫ w, u n i (Z 0 w)*u n j (Z s w) ∂P
    have piece (i j) : Tendsto (fun n => (∑ s ∈ Finset.Ico 1 n, |a n s i j|)/τ n) atTop (𝓝 0) := by
      have lag := regression_score_lag_covariances P _ Z marg μ G mG conditional A ref Q cuts K hlo rangeK r1 τ hτ C M φ hC hM rate mix pair
        (b i) (b j) (mb i) (mb j) B bp (hb i) (hb j) _ _ (hl i) (hl j) _ _ (fun n => mq n i) (fun n => mq n j)
        (quant.mono fun n h x => ⟨(h i).1 x,(h j).1 x⟩) (fun _ => 0)
      apply lag.congr'
      filter_upwards [means] with n hn
      simp only [Nat.zero_add]
      change (∑ s ∈ Finset.Ico 1 n, |a n s i j - (∫ w, u n i (Z 0 w) ∂P)*(∫ w, u n j (Z s w) ∂P)|)/_ = _
      simp only [hn,zero_mul,sub_zero]
    have vform n s : v n s = ∑ i, ∑ j, a n s i j := by
      change (∫ w, (∑ i, u n i (Z 0 w))*(∑ j, u n j (Z s w)) ∂P) = _
      have ig i j : Integrable (fun w => u n i (Z 0 w)*u n j (Z s w)) P := (lp n 0 i).integrable_mul (lp n s j)
      simp only [Finset.sum_mul_sum]
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => ig i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => ig i j
    have lim := tendsto_finset_sum (Finset.univ (α := Fin d)) (fun i _ => tendsto_finset_sum Finset.univ (fun j _ => piece i j))
    simp only [Finset.sum_const_zero] at lim
    apply squeeze_zero' (pos.mono fun n hn => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hn.le) _ lim
    filter_upwards [pos] with n hn
    simp only [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hn.le
    calc
      _ ≤ ∑ s ∈ Finset.Ico 1 n, ∑ i, ∑ j, |a n s i j| := by
        apply Finset.sum_le_sum; intro s _
        rw [vform]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · intro bsize pb cube ε he
    let L := 1+∑ i, l i
    have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hl i).le)
    have ls j : l j ∈ Ioc 0 L := ⟨hl j,by
      have := Finset.single_le_sum (s := Finset.univ) (fun i _ => (hl i).le) (Finset.mem_univ j)
      dsimp [L]; linarith⟩
    simpa only [Nat.zero_add] using regression_block_lindeberg P _ Z mZ μ G mG conditional A ref Q cuts K hlo rangeK r1 τ hτ count C hC pair
      l L hL ls b B bp.le hb _ (quant.mono fun n hn j => (hn j).1) bsize (fun _ => 0) pb cube ε he
end
end ExtremalQR.PointProcess
